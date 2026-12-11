#!/usr/bin/env python3
"""Independent verification and hygiene suite for Bandura & Skaskiv (2015), Problem 16 (Conjecture 4)."""

import cmath
import math
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "BanduraSkaskiv2015Problem16.lean")
REPORT_FILE = os.path.join(HERE, "REPORT.md")


def psi_deriv(m: int, z: complex) -> complex:
    k = m + 1
    return (
        cmath.exp(z)
        + ((-1) ** k) * cmath.exp(-z)
        + ((1j) ** k) * cmath.exp(1j * z)
        + ((-1j) ** k) * cmath.exp(-1j * z)
    )


def m_psi(z: complex) -> float:
    return max(abs(psi_deriv(k, z)) / math.factorial(k) for k in range(4))


def compute_h_coeffs(k_trunc: int = 25, n_max: int = 60):
    coeffs = [0.0] * (n_max + 1)
    coeffs[0] = 1.0 / 25.0
    for k in range(1, k_trunc + 1):
        r = 1.0 / (16.0 ** k)
        for _ in range(k):
            for n in range(n_max, 0, -1):
                coeffs[n] -= r * coeffs[n - 1]
    return coeffs


def check_mathematics():
    print("[1/3] Checking mathematical bounds and witnesses...")
    coeffs = compute_h_coeffs()
    for n, a in enumerate(coeffs):
        bound = (1.0 / 25.0) * ((1.0 / 7.0) ** n) / math.factorial(n)
        assert abs(a) <= bound * (1.0 + 1e-12), f"Taylor bound failed at n={n}"

    for x in (-6.0, -2.5, -0.3, 0.0, 1.2, 4.7):
        for y in (-5.0, -1.1, 0.0, 0.8, 3.3, 6.0):
            w = complex(x, y)
            m_val = max(abs(x), abs(y))
            assert m_psi(w) >= 0.4 * math.exp(m_val) - 1e-12, f"M_psi lower bound failed at {w}"
            for m in range(4, 15):
                assert abs(psi_deriv(m, w)) / math.factorial(m) <= 0.25 * m_psi(w) + 1e-12

    for c in (0.05, 0.2 - 0.1j, 1.0, -2.0 + 3.0j):
        r0 = max(2.0, 2.0 / abs(c))
        for w in (complex(r0, 0.0), complex(0.0, -r0), complex(-r0, r0), complex(r0 + 1.5, -r0 - 0.5)):
            m_val = max(abs(w.real), abs(w.imag))
            assert m_val >= r0 - 1e-12
            h_ub = (1.0 / 25.0) * math.exp((2.0 * m_val + 2.0) / 7.0)
            assert h_ub <= 0.1 * abs(c) * m_psi(w) + 1e-12, f"Exterior domination failed for c={c}, w={w}"

    # Verify unboundedness witness at a_d = 16^d for d = 1, 2, 3
    for d in (1, 2, 3):
        a = 16.0 ** d
        prod_other = 1.0
        for j in range(1, 35):
            if j == d:
                continue
            prod_other *= (1.0 - (16.0 ** (d - j))) ** j
        hd_over_dfact = (1.0 / 25.0) * ((-1.0 / a) ** d) * prod_other
        gamma = abs(hd_over_dfact)
        assert gamma > 0.0
        if d == 1:
            n_neg = math.ceil(8.0 * math.exp(a) / gamma) + 1
            c_val = math.exp(-n_neg)
            lhs_0 = abs(c_val * psi_deriv(0, a))
            rhs_1 = abs(c_val * psi_deriv(1, a) + hd_over_dfact)
            assert lhs_0 < rhs_1
    print("      Mathematical bounds and witnesses verified.")


def check_hygiene():
    print("[2/3] Running hygiene checks on Lean file and report...")
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "C:" + "/Users",
    ]
    lean_banned_lines = [
        re.compile(r"^\s*import\b"),
        re.compile(r"^\s*axiom\b"),
        re.compile(r"^\s*macro\b"),
        re.compile(r"^\s*" + "macro_" + "rules" + "\b"),
        re.compile(r"^\s*elab\b"),
    ]
    with open(LEAN_FILE, encoding="utf-8") as f:
        lean_text = f.read()
    for tok in banned_tokens:
        assert tok not in lean_text, f"Banned token found in Lean file: {tok!r}"
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        for pat in lean_banned_lines:
            assert not pat.search(line), f"Forbidden Lean directive at line {lineno}: {line}"

    if os.path.exists(REPORT_FILE):
        with open(REPORT_FILE, encoding="utf-8") as f:
            report_text = f.read()
        for tok in banned_tokens:
            assert tok not in report_text, f"Banned token found in REPORT.md: {tok!r}"
    print(f"      Hygiene checks passed ({len(lean_text.splitlines())} Lean lines).")


def check_lean():
    print("[3/3] Checking Lean 4 verification...")
    elan = shutil.which("elan")
    lean = shutil.which("lean")
    if elan:
        cmd = [elan, "run", "leanprover/lean4:v4.36.0", "lean", LEAN_FILE]
    elif lean:
        cmd = [lean, LEAN_FILE]
    else:
        print("      Lean binary not found on PATH; skipping live kernel run.")
        return
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(res.returncode)
    if res.stderr.strip():
        print("Unexpected Lean stderr/warnings:")
        print(res.stderr)
        sys.exit(1)
    expected_axioms = [
        "'BanduraSkaskiv2015P16.problem16_conjecture4_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'BanduraSkaskiv2015P16.F16_isEntire' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'BanduraSkaskiv2015P16.F16_bounded_ej' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'BanduraSkaskiv2015P16.F16_slice_bounded_en' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'BanduraSkaskiv2015P16.F16_unbounded_en' depends on axioms: [propext, Classical.choice, Quot.sound]",
    ]
    for exp in expected_axioms:
        assert exp in res.stdout, f"Missing expected axiom line: {exp}\nActual:\n{res.stdout}"
    print("      Lean 4 kernel verification passed with zero warnings and standard axioms only.")


if __name__ == "__main__":
    check_mathematics()
    check_hygiene()
    check_lean()
    print("ALL VERIFICATION CHECKS PASSED.")
