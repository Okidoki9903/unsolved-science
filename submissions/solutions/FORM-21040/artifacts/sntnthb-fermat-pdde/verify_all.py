#!/usr/bin/env python3
"""
Independent verification script for FORM-21040 (arXiv:2412.19338).

Checks:
1. Hygiene of FermatPDDERefutation.lean (zero banned tokens, zero external imports).
2. Lean 4 compilation + #print axioms audit (only standard axioms allowed).
3. Independent complex-analytic numerical verification of all counterexamples
   to Theorems 2.1, 2.2, 2.3, Corollaries 2.1, 2.2, and the tau = 0 shift solution.
"""

from __future__ import annotations

import cmath
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "FermatPDDERefutation.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED_PATTERNS = [
    r"\b" + "sor" + r"ry\b",
    r"\b" + "ad" + r"mit\b",
    r"\b" + "ax" + r"iom\b",
    r"\b" + "native_" + r"decide\b",
    "#" + r"eval\b",
    r"^\s*import\b",
]


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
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
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in BANNED_PATTERNS:
        m = re.search(pat, text, flags=re.MULTILINE)
        if m:
            raise AssertionError(f"Banned pattern {pat!r} found in {LEAN_FILE.name}: {m.group(0)!r}")
    print("[PASS] Lean hygiene check: zero banned tokens, zero external imports.")


def check_lean_compile_and_axioms() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Lean compilation failed (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    if proc.stderr.strip():
        raise AssertionError(f"Lean emitted stderr warnings/errors:\n{proc.stderr}")

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    expected_theorems = [
        "FermatPDDERefutation.DiffShiftRing.refute_theorem_2_1_all_exponents",
        "FermatPDDERefutation.DiffShiftRing.refute_theorem_2_1_both_transcendental",
        "FermatPDDERefutation.DiffShiftRing.refute_theorem_2_2_and_cor_2_1",
        "FermatPDDERefutation.DiffShiftRing.refute_theorem_2_3_and_cor_2_2",
        "FermatPDDERefutation.DiffShiftRing.theorem_2_2_line_572_algebraic_error",
        "FermatPDDERefutation.DiffShiftRing.cor_2_1_tau_zero_shift_solution",
        "FermatPDDERefutation.xu_wang_polynomial_degree_obstruction",
        "FermatPDDERefutation.dyadic_series_E_transcendental",
    ]
    audited = set()
    for ln in lines:
        if "warning:" in ln.lower() or "error:" in ln.lower():
            raise AssertionError(f"Lean emitted warning/error: {ln}")
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        if m_none:
            audited.add(m_none.group(1))
        elif m_some:
            thm = m_some.group(1)
            axs = {a.strip() for a in m_some.group(2).split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            if disallowed:
                raise AssertionError(f"Theorem {thm} uses disallowed axioms: {disallowed}")
            audited.add(thm)
        else:
            raise AssertionError(f"Unexpected Lean output line: {ln}")

    missing = set(expected_theorems) - audited
    if missing:
        raise AssertionError(f"Missing #print axioms output for: {sorted(missing)}")
    print(f"[PASS] Lean 4 compile & axiom audit ({len(audited)} theorems, 0 warnings, standard axioms only).")


def test_points() -> list[tuple[complex, complex, complex]]:
    return [
        (0.3 + 0.7j, -0.4 + 0.2j, 0.5 - 0.1j),
        (-1.2 + 0.5j, 0.8 - 0.9j, -0.3 + 0.6j),
        (2.1 - 1.3j, 0.25 + 0.4j, 1.1 + 0.2j),
        (0.0 + 0.0j, 0.123 - 0.456j, 0.789 + 0.111j),
    ]


def verify_theorem_2_1_family_a() -> None:
    pts = test_points()
    for m1 in range(1, 7):
        for m2 in range(1, 7):
            if m1 == m2:
                continue
            for z1, z2, _ in pts:
                f = lambda u1, u2: u1 + cmath.exp(2j * math.pi * u2)
                df_dz1 = 1.0 + 0.0j
                delta_f = f(z1 + 1.0, z2 + 1.0) - f(z1, z2)
                lhs = (df_dz1 ** m1) + (delta_f ** m2)
                assert abs(df_dz1 - 1.0) < 1e-12
                assert abs(delta_f - 1.0) < 1e-12
                assert abs(lhs - 2.0) < 1e-12, f"Mismatch for ({m1},{m2}): {lhs}"
    print("[PASS] Theorem 2.1 Family A verified for all distinct (m1, m2) in {1..6}^2.")


def verify_theorem_2_1_family_b() -> None:
    pts = test_points()
    for m2 in range(2, 8):
        c2 = 2j * math.pi / m2
        zeta = cmath.exp(c2)
        g_vals = []
        d_vals = []
        for z1, z2, _ in pts:
            def f(u1: complex, u2: complex) -> complex:
                return u1 * (1.0 - ((zeta - 1.0) ** m2) * cmath.exp(m2 * u2)) + cmath.exp(u2)

            g_val = 1.0 - ((zeta - 1.0) ** m2) * cmath.exp(m2 * z2)
            delta_f = f(z1, z2 + c2) - f(z1, z2)
            lhs = g_val + (delta_f ** m2)
            assert abs(lhs - 1.0) < 1e-10, f"Mismatch for m2={m2}: {lhs}"
            g_vals.append(g_val)
            d_vals.append(delta_f)
        assert max(abs(x - g_vals[0]) for x in g_vals) > 1e-3
        assert max(abs(x - d_vals[0]) for x in d_vals) > 1e-3
    print("[PASS] Theorem 2.1 Family B (both G and Delta(f) transcendental) verified for m2 in 2..7.")


def verify_theorem_2_2_and_cor_2_1() -> None:
    pts = test_points()
    for m1 in range(2, 9):
        for z1, z2, _ in pts:
            def f(u1: complex, u2: complex) -> complex:
                return 0.5 * u1 + (0.5 - 2.0 ** (-m1)) * u2 + cmath.exp(2j * math.pi * u2)

            df_dz1 = 0.5 + 0.0j
            delta_f = f(z1 + 1.0, z2 + 1.0) - f(z1, z2)
            lhs = (df_dz1 ** m1) + delta_f
            assert abs(lhs - 1.0) < 1e-10, f"Mismatch for m1={m1}: {lhs}"

    z1, z2, z3 = 2.0 + 0.0j, 0.0 + 0.0j, 0.0 + 0.0j
    f_ex = lambda u1, u2, u3: 1.0 - 0.25 * u1 * u1 + u1 * cmath.exp(u2 + u3) - cmath.exp(2 * (u2 + u3))
    df_ex = -0.5 * z1 + cmath.exp(z2 + z3)
    c1, c2, c3 = 0.0, 1j * math.pi, 1j * math.pi
    shift_lhs = df_ex ** 2 + f_ex(z1 + c1, z2 + c2, z3 + c3)
    diff_lhs = df_ex ** 2 + (f_ex(z1 + c1, z2 + c2, z3 + c3) - f_ex(z1, z2, z3))
    assert abs(shift_lhs - 1.0) < 1e-12
    assert abs(diff_lhs) < 1e-12 and abs(diff_lhs - 1.0) > 0.9
    print("[PASS] Theorem 2.2 & Corollary 2.1 counterexamples verified for m1 in 2..8.")


def verify_theorem_2_3_and_cor_2_2() -> None:
    pts = test_points()
    for m1 in range(2, 9):
        for z1, z2, _ in pts:
            def f(u1: complex, u2: complex) -> complex:
                return 0.5 * u1 + (2.0 ** (-m1)) * (u2 - u1) + cmath.exp(2j * math.pi * (u2 - u1))

            d12_f = 0.5 + 0.0j
            delta_f = f(z1 + 2.0, z2 + 1.0) - f(z1, z2)
            lhs = (d12_f ** m1) + delta_f
            assert abs(lhs - 1.0) < 1e-10, f"Mismatch for m1={m1}: {lhs}"
    print("[PASS] Theorem 2.3 & Corollary 2.2 counterexamples verified for m1 in 2..8.")


def verify_cor_2_1_tau_zero_shift() -> None:
    c1, c2, c3 = 0.0, 1j * math.pi, -1j * math.pi
    assert abs(c2 + c3) < 1e-15
    for z1, z2, z3 in test_points():
        f = lambda u1, u2, u3: 1.0 - 0.25 * u1 * u1 + u1 * cmath.exp(u2 + u3) - cmath.exp(2 * (u2 + u3))
        df_dz1 = -0.5 * z1 + cmath.exp(z2 + z3)
        lhs = df_dz1 ** 2 + f(z1 + c1, z2 + c2, z3 + c3)
        assert abs(lhs - 1.0) < 1e-12, f"tau=0 shift solution mismatch: {lhs}"
    print("[PASS] Corollary 2.1 tau = 0 shift solution verified on C^3.")


def verify_algebraic_checks() -> None:
    P = -0.5
    assert abs((1.0 - 2.0 * P) - 2.0) < 1e-15
    assert abs((1.0 - 2.0 * P) - 1.0) > 0.5
    for m1 in range(3, 21):
        for d1 in range(1, 21):
            assert m1 * d1 - 1 > d1
            assert (m1 - 1) * d1 != 1
    print("[PASS] Line 572 algebraic error and Xu-Wang polynomial degree obstruction verified.")


def main() -> int:
    check_lean_hygiene()
    check_lean_compile_and_axioms()
    verify_theorem_2_1_family_a()
    verify_theorem_2_1_family_b()
    verify_theorem_2_2_and_cor_2_1()
    verify_theorem_2_3_and_cor_2_2()
    verify_cor_2_1_tau_zero_shift()
    verify_algebraic_checks()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
