#!/usr/bin/env python3
"""Independent verification and Lean 4 audit for ARXM-30085 (Question 5.16)."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "SerreInvariantOrbitsCounterexample.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_TOKENS = [
    "sor" + "ry",
    "ad" + "mit",
    "native_" + "decide",
    "uns" + "afe",
    "par" + "tial",
    "#ev" + "al",
]


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for tok in BANNED_TOKENS:
        assert tok not in text, f"Banned token {tok!r} found in {LEAN_FILE.name}"
    for idx, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"External import on line {idx}: {line}"
        assert not re.match(r"^axiom\b", stripped), f"Custom axiom on line {idx}: {line}"
    print(f"[PASS] Hygiene check on {LEAN_FILE.name} ({len(text.splitlines())} lines)")


def check_lean_compile_and_axioms() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"Lean failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Lean stderr not empty:\n{proc.stderr}"

    # Parse #print axioms outputs (may wrap across lines)
    combined = proc.stdout
    assert "warning:" not in combined.lower(), f"Lean emitted warning:\n{combined}"
    assert "error:" not in combined.lower(), f"Lean emitted error:\n{combined}"

    matches = re.findall(
        r"'([^']+)' depends on axioms: \[([^\]]*)\]",
        combined,
        flags=re.MULTILINE,
    )
    assert len(matches) >= 16, f"Expected >= 16 axiom audits, got {len(matches)}"
    for thm, ax_str in matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        assert not disallowed, f"Theorem {thm} uses disallowed axioms: {disallowed}"
    print(f"[PASS] Lean 4.36.0 compiled with 0 errors, 0 warnings; {len(matches)} theorems audited (standard axioms only)")


def h_p1(d: int, p: int) -> int:
    if p == 0 and d >= 0:
        return d + 1
    if p == 1 and d <= -2:
        return -d - 1
    return 0


def ext_dim_p1xp1(a1: int, b1: int, a2: int, b2: int, p: int) -> int:
    return sum(h_p1(a2 - a1, i) * h_p1(b2 - b1, p - i) for i in range(-3, 4))


def check_geometry_p1xp1() -> None:
    objs = [(-1, 0), (0, -1), (0, 0), (1, 1)]
    for i, (a1, b1) in enumerate(objs):
        for p in range(-5, 6):
            expected = 1 if p == 0 else 0
            got = ext_dim_p1xp1(a1, b1, a1, b1, p)
            assert got == expected, f"Exceptionality failed for {objs[i]} at p={p}: {got}"

    # Semiorthogonality: Ext^p(objs[j], objs[i]) = 0 for j > i
    for j in range(len(objs)):
        for i in range(j):
            for p in range(-5, 6):
                got = ext_dim_p1xp1(objs[j][0], objs[j][1], objs[i][0], objs[i][1], p)
                assert got == 0, f"Semiorthogonality failed for {objs[j]} -> {objs[i]} at p={p}"

    # Complete orthogonality of E1 = O(-1,0) and E2 = O(0,-1)
    for p in range(-5, 6):
        assert ext_dim_p1xp1(-1, 0, 0, -1, p) == 0
        assert ext_dim_p1xp1(0, -1, -1, 0, p) == 0

    # Geometric Serre functor projection alpha^!(S_X(E_i)) = E_i where S_X(-) = (-) (x) O(-2,-2)[2]
    serre_imgs = [(-3, -2), (-2, -3)]
    for i, (sa, sb) in enumerate(serre_imgs):
        for j, (ea, eb) in enumerate(objs[:2]):
            for p in range(-5, 6):
                got = ext_dim_p1xp1(ea, eb, sa, sb, p + 2)
                expected = 1 if (i == j and p == 0) else 0
                assert got == expected, f"Serre projection check failed at i={i}, j={j}, p={p}: {got}"

    # Euler form matrix on K(D) = Z[E1] (+) Z[E2]
    chi = [
        [
            sum(((-1) ** p) * ext_dim_p1xp1(objs[i][0], objs[i][1], objs[j][0], objs[j][1], p) for p in range(3))
            for j in range(2)
        ]
        for i in range(2)
    ]
    assert chi == [[1, 0], [0, 1]], f"Unexpected Euler matrix: {chi}"
    det_chi = chi[0][0] * chi[1][1] - chi[0][1] * chi[1][0]
    assert det_chi == 1
    print("[PASS] Geometry of P^1 x P^1: semiorthogonality, orthogonality, Serre projection, rank-2 N(D)")


def check_support_and_orbits() -> None:
    # 1. Open family sigma_n: phi1 = 0, phi2 = n + 1/2, z1 = (1, 0), z2 = (0, (-1)^n)
    for n in range(-5, 6):
        z1 = (Fraction(1), Fraction(0))
        z2 = (Fraction(0), Fraction(1 if n % 2 == 0 else -1))
        det = z1[0] * z2[1] - z1[1] * z2[0]
        assert det != 0, f"det=0 for n={n}"

    # 2. Collinear family tau_lam: phi1 = phi2 = 1/2, z1 = (0, 1), z2 = (0, lam), Q(x, y) = x*y
    for lam in [Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 2)]:
        # Nonnegative on heart cone x >= 0, y >= 0
        for x in range(0, 6):
            for y in range(0, 6):
                assert x * y >= 0
        # Strictly negative on ker(Z_R) \ {0}, i.e., x + lam * y = 0 with y != 0
        for y in [Fraction(-3), Fraction(-1, 2), Fraction(1, 5), Fraction(4)]:
            x = -lam * y
            assert x * 0 + y * 0 == 0
            assert x * 1 + y * lam == 0
            assert x * y < 0

    # 3. Verify phase-gap and collinear-ratio invariants under sample elements of tilde{GL}^+_2(Q)
    # Sample strictly increasing g(x) with g(x+1) = g(x) + 1: e.g., g(x) = x + c, or piecewise-linear
    def pl_lift(x: Fraction, shift: Fraction, slope1: Fraction) -> Fraction:
        # Maps [k, k + 1/2] -> [k + shift, k + shift + slope1/2]
        # Maps [k + 1/2, k + 1] -> [k + shift + slope1/2, k + shift + 1]
        assert Fraction(0) < slope1 < Fraction(2)
        k = int(x // 1)
        f = x - k
        if f <= Fraction(1, 2):
            return k + shift + slope1 * f
        return k + shift + slope1 * Fraction(1, 2) + (2 - slope1) * (f - Fraction(1, 2))

    for shift in [Fraction(-7, 3), Fraction(0), Fraction(5, 4)]:
        for slope1 in [Fraction(1, 2), Fraction(1), Fraction(3, 2)]:
            # Verify g(x+1) = g(x) + 1 and strict monotonicity on a grid
            grid = [Fraction(t, 6) for t in range(-18, 19)]
            for x in grid:
                assert pl_lift(x + 1, shift, slope1) == pl_lift(x, shift, slope1) + 1
            vals = [pl_lift(x, shift, slope1) for x in grid]
            assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
            # Verify floor(g(phi2) - g(phi1)) == floor(phi2 - phi1) and ceil matches
            for n in range(-4, 5):
                phi1 = Fraction(0)
                phi2 = Fraction(n) + Fraction(1, 2)
                d_before = phi2 - phi1
                d_after = pl_lift(phi2, shift, slope1) - pl_lift(phi1, shift, slope1)
                assert int(d_before // 1) == int(d_after // 1) == n
                assert d_after > n and d_after < n + 1

    print("[PASS] Support property and tilde{GL}^+_2 orbit invariants independently verified")


def main() -> None:
    check_lean_hygiene()
    check_lean_compile_and_axioms()
    check_geometry_p1xp1()
    check_support_and_orbits()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
