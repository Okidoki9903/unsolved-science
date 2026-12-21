#!/usr/bin/env python3
"""
Independent verification suite for FORM-20857 Question 21 (arXiv:2610.22248):
Asymptotic number of isomorphism classes of all n-dimensional evolution F_q-algebras.
"""

from __future__ import annotations

import itertools
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "EvolutionAsymptotics.lean"


def find_lean() -> str:
    which = shutil.which("lean")
    if which:
        return which
    exe = "lean.exe" if os.name == "nt" else "lean"
    candidate = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / exe
    )
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate Lean 4.36.0 executable")


def audit_files() -> None:
    print("[1/4] Running static hygiene and zero-loophole audit...")
    banned_anywhere = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
    ]
    lean_forbidden_kw = [
        r"(?m)^\s*import\b",
        r"(?m)^\s*axiom\b",
        r"(?m)^\s*macro\b",
        r"(?m)^\s*macro_rules\b",
        r"(?m)^\s*elab\b",
        r"(?m)^\s*unsafe\b",
        r"(?m)^\s*opaque\b",
    ]
    for path in sorted(HERE.iterdir()):
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_anywhere:
            if tok.lower() in lower:
                raise AssertionError(f"Banned token detected in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for pat in lean_forbidden_kw:
                if re.search(pat, text):
                    raise AssertionError(
                        f"Forbidden Lean declaration matching {pat!r} in {path.name}"
                    )
    print("  OK: Static audit passed across all deliverables.")


def verify_lean() -> None:
    print("[2/4] Compiling standalone Lean 4 proof and checking axioms...")
    lean_exe = find_lean()
    proc = subprocess.run(
        [lean_exe, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr output:\n{proc.stderr}")

    expected_theorems = [
        "EvoAsymptotics.uniqueness_of_natural_basis",
        "EvoAsymptotics.burnside_upper_bound",
        "EvoAsymptotics.question21_asymptotic",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    for ln in lines:
        if "warning:" in ln or "error:" in ln:
            raise AssertionError(f"Unexpected Lean diagnostic: {ln}")

    for thm in expected_theorems:
        prefix = f"'{thm}' depends on axioms: ["
        matching = [ln for ln in lines if ln.startswith(prefix) and ln.endswith("]")]
        if len(matching) != 1:
            raise AssertionError(f"Missing axiom print for {thm}. Output:\n{proc.stdout}")
        body = matching[0][len(prefix) : -1]
        used = {a.strip() for a in body.split(",") if a.strip()}
        if not used.issubset(allowed_axioms):
            raise AssertionError(f"Disallowed axioms for {thm}: {used}")
        print(f"  OK: {thm} -> {sorted(used)}")


def mat_mul_f2(a: list[list[int]], b: list[list[int]], n: int) -> list[list[int]]:
    c = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                s ^= a[i][k] & b[k][j]
            c[i][j] = s
    return c


def inv_mats_f2(n: int) -> list[tuple[list[list[int]], list[list[int]]]]:
    res = []
    for bits in range(1 << (n * n)):
        a = [[(bits >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
        aug = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(a)]
        ok = True
        for col in range(n):
            piv = -1
            for r in range(col, n):
                if aug[r][col]:
                    piv = r
                    break
            if piv == -1:
                ok = False
                break
            aug[col], aug[piv] = aug[piv], aug[col]
            for r in range(n):
                if r != col and aug[r][col]:
                    for c in range(2 * n):
                        aug[r][c] ^= aug[col][c]
        if ok:
            res.append((a, [row[n:] for row in aug]))
    return res


def mat_to_int(m: list[list[int]], n: int) -> int:
    v = 0
    for i in range(n):
        for j in range(n):
            if m[i][j]:
                v |= 1 << (i * n + j)
    return v


def int_to_mat(v: int, n: int) -> list[list[int]]:
    return [[(v >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]


def verify_small_exact_f2() -> None:
    print("[3/4] Exhaustive exact verification over F_2 for n = 1, 2, 3...")
    expected_counts = {1: (2, 2), 2: (9, 10), 3: (85, 104)}
    for n, (exp_iso, exp_orbits) in expected_counts.items():
        gl = inv_mats_f2(n)
        total = 1 << (n * n)
        parent = list(range(total))
        p_sn = list(range(total))

        def find(arr: list[int], x: int) -> int:
            while arr[x] != x:
                arr[x] = arr[arr[x]]
                x = arr[x]
            return x

        def union(arr: list[int], x: int, y: int) -> None:
            rx, ry = find(arr, x), find(arr, y)
            if rx != ry:
                arr[rx] = ry

        perms = list(itertools.permutations(range(n)))
        crit_holds = 0
        for bits in range(total):
            m = int_to_mat(bits, n)
            for pi in perms:
                m2 = [[m[pi[i]][pi[j]] for j in range(n)] for i in range(n)]
                union(p_sn, bits, mat_to_int(m2, n))

            ker = []
            for x in range(1 << n):
                if all(
                    (sum(m[i][j] & ((x >> j) & 1) for j in range(n)) & 1) == 0
                    for i in range(n)
                ):
                    ker.append(x)
            ker_set = set(ker)
            r = len(ker).bit_length() - 1
            min_wt = min((bin(w).count("1") for w in ker if w != 0), default=n + 1)
            satisfies_crit = min_wt >= r + 2
            if satisfies_crit:
                crit_holds += 1

            for p_mat, q_mat in gl:
                valid = True
                for k in range(n):
                    for l in range(k + 1, n):
                        h = 0
                        for i in range(n):
                            if q_mat[i][k] and q_mat[i][l]:
                                h |= 1 << i
                        if h not in ker_set:
                            valid = False
                            break
                    if not valid:
                        break
                if valid:
                    is_mon = all(sum(q_mat[i]) == 1 for i in range(n))
                    if satisfies_crit and not is_mon:
                        raise AssertionError(
                            f"Minimum-weight criterion violated at n={n}, bits={bits}"
                        )
                    m2 = mat_mul_f2(p_mat, mat_mul_f2(m, q_mat, n), n)
                    union(parent, bits, mat_to_int(m2, n))

        iso_classes = len({find(parent, x) for x in range(total)})
        sn_orbits = len({find(p_sn, x) for x in range(total)})
        if iso_classes != exp_iso or sn_orbits != exp_orbits:
            raise AssertionError(
                f"Mismatch at n={n}: got iso={iso_classes}, orbits={sn_orbits}"
            )
        assert iso_classes <= sn_orbits
        print(
            f"  OK: n={n}, q=2 -> E_{n}(2)={iso_classes}, "
            f"S_{n}-orbits={sn_orbits}, q^(n^2)/n!={total/math.factorial(n):.2f}, "
            f"crit_holds={crit_holds}/{total}, violations=0"
        )


def verify_sandwich_numerics() -> None:
    print("[4/4] Verifying explicit finite-n sandwich error decay...")
    for q in (2, 3, 5):
        prev_hi = float("inf")
        prev_lo = float("inf")
        for n in (20, 30, 50):
            term_diag = (1 + (q - 1) * q ** (-n / 2)) ** n - 1
            term_mid = sum(
                (n * (q - 1) * q ** (-n / 2)) ** m
                * (1 + (q - 1) * q ** (-(n - m) / 2)) ** (n - m)
                for m in range(2, n // 2 + 1)
            )
            term_high = math.factorial(n) * ((q - 1) ** n) * (q ** (-3 * n * n / 8))
            eps_high = term_diag + term_mid + term_high

            r0 = max(2, int(math.isqrt(2 * n)))
            p_rank = (2**r0) * (q ** (-(r0**2)))
            p_wt = sum(
                math.comb(n, s) * ((q - 1) ** s) for s in range(1, r0 + 1)
            ) * (q ** (-n))
            eps_low = p_rank + p_wt + eps_high
            assert eps_high < prev_hi and eps_low < prev_lo
            assert eps_high < 0.05 and eps_low < 0.1
            prev_hi, prev_lo = eps_high, eps_low
        print(f"  OK: q={q} at n=50 -> eps_high={prev_hi:.2e}, eps_low={prev_lo:.2e}")


def main() -> None:
    audit_files()
    verify_lean()
    verify_small_exact_f2()
    verify_sandwich_numerics()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
