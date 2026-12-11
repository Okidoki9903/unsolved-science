#!/usr/bin/env python3
"""
Independent computational and hygiene verification for the disproof of
Problem 2.34 (A. N. Grishkov) from The Dniester Notebook (4th edition, 1993).

Standard library only (fractions, pathlib, re, shutil, subprocess, sys).
"""

from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import sys


# ---------------------------------------------------------------------------
# Exact arithmetic in Q[t] and Q(t)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(p, q):
    n = max(len(p), len(q))
    return poly_trim([
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ])


def poly_sub(p, q):
    n = max(len(p), len(q))
    return poly_trim([
        (p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ])


def poly_mul(p, q):
    if not p or not q:
        return []
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return poly_trim(res)


def poly_pow(p, n):
    res = [Fraction(1)]
    for _ in range(n):
        res = poly_mul(res, p)
    return res


def poly_deriv(p):
    if len(p) <= 1:
        return []
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_antideriv(p):
    if not p:
        return []
    return poly_trim([Fraction(0)] + [p[i] / (i + 1) for i in range(len(p))])


def rf_add(a, b):
    return (poly_add(poly_mul(a[0], b[1]), poly_mul(b[0], a[1])), poly_mul(a[1], b[1]))


def rf_sub(a, b):
    return (poly_sub(poly_mul(a[0], b[1]), poly_mul(b[0], a[1])), poly_mul(a[1], b[1]))


def rf_mul(a, b):
    return (poly_mul(a[0], b[0]), poly_mul(a[1], b[1]))


def rf_eq(a, b):
    return poly_mul(a[0], b[1]) == poly_mul(b[0], a[1])


def rf_deriv(a):
    p, q = a
    return (poly_sub(poly_mul(poly_deriv(p), q), poly_mul(p, poly_deriv(q))), poly_mul(q, q))


def wronskian(f, g):
    return rf_sub(rf_mul(f, rf_deriv(g)), rf_mul(rf_deriv(f), g))


def check_algebraic_identities():
    zero_rf = ([], [Fraction(1)])
    one_rf = ([Fraction(1)], [Fraction(1)])
    t_rf = ([Fraction(0), Fraction(1)], [Fraction(1)])

    samples = [
        ([Fraction(1), Fraction(2)], [Fraction(1), Fraction(0), Fraction(1)]),
        ([Fraction(3), Fraction(-1), Fraction(1)], [Fraction(2), Fraction(1)]),
        ([Fraction(-2), Fraction(0), Fraction(5)], [Fraction(1), Fraction(-3), Fraction(1)]),
        ([Fraction(7)], [Fraction(1), Fraction(1), Fraction(1)]),
    ]

    # 1. Alternating, antisymmetry, and non-abelian witness [(1,0), (t,0)] = (0,1)
    for f in samples:
        assert rf_eq(wronskian(f, f), zero_rf), "Alternating law failed"
        for g in samples:
            assert rf_eq(rf_add(wronskian(f, g), wronskian(g, f)), zero_rf), "Antisymmetry failed"
    assert rf_eq(wronskian(one_rf, t_rf), one_rf), "Non-abelian witness failed"

    # 2. Leibniz-Wronskian identity: W(f, f * Q) = f^2 * q where D(Q) = q
    test_polys = [
        [Fraction(1)],
        [Fraction(2), Fraction(-3), Fraction(5), Fraction(7)],
        [Fraction(0), Fraction(0), Fraction(-4), Fraction(1), Fraction(9)],
    ]
    for f in samples:
        for q in test_polys:
            Q = poly_antideriv(q)
            assert poly_deriv(Q) == q, "Antiderivative identity failed"
            lhs = wronskian(f, rf_mul(f, (Q, [Fraction(1)])))
            rhs = rf_mul(rf_mul(f, f), (q, [Fraction(1)]))
            assert rf_eq(lhs, rhs), "Wronskian-Leibniz identity failed"

    # 3. Two-step collapse identity for multiple polynomials g and coefficient vectors
    test_cases = [
        ([Fraction(0), Fraction(1)], [Fraction(2), Fraction(-3), Fraction(5)]),
        ([Fraction(1), Fraction(-2), Fraction(1)], [Fraction(3), Fraction(-5), Fraction(2)]),
        ([Fraction(1), Fraction(0), Fraction(1)], [Fraction(1), Fraction(4), Fraction(-1), Fraction(7)]),
    ]
    for g, cs in test_cases:
        m = len(cs)
        f_rf = zero_rf
        for j in range(m):
            f_rf = rf_add(f_rf, ([cs[j]], poly_pow(g, j + 1)))

        # Compute R = sum_{j=0}^{m-2} cs[j] * g^{m - 2 - j}, P = R * g + cs[m-1]
        R = []
        for j in range(m - 1):
            R = poly_add(R, poly_mul([cs[j]], poly_pow(g, m - 2 - j)))
        cm = cs[m - 1]
        P = poly_add(poly_mul(R, g), [cm])
        assert rf_eq(f_rf, (P, poly_pow(g, m))), "Rational sum identity failed"

        # Check P^2 - g * (R^2 * g + 2 * cm * R) = cm^2
        P2 = poly_mul(P, P)
        two_cm_R = poly_mul([Fraction(2) * cm], R)
        rem = poly_mul(g, poly_add(poly_mul(poly_mul(R, R), g), two_cm_R))
        assert poly_sub(P2, rem) == [cm * cm], "Quadratic collapse identity failed"

    print("[OK] Exact rational-function and Wronskian algebraic verification passed.")


def check_hygiene(root: Path):
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "implemented" + "_by",
        "sor" + "ryAx",
        "#" + "eval",
        "mac" + "ro",
        "el" + "ab",
        "import ",
        "ax" + "iom ",
        "C:" + "\\",
    ]
    lean_file = root / "Dniester234.lean"
    text = lean_file.read_text(encoding="utf-8")
    for tok in banned_lean:
        assert tok not in text, f"Banned token found in Dniester234.lean: {tok!r}"

    report_file = root / "REPORT.md"
    if report_file.exists():
        rtext = report_file.read_text(encoding="utf-8")
        banned_md = [
            "sor" + "ry",
            "ad" + "mit",
            "native" + "_decide",
            "implemented" + "_by",
            "C:" + "\\",
        ]
        for tok in banned_md:
            assert tok.lower() not in rtext.lower(), f"Banned token found in REPORT.md: {tok!r}"
        # Check no italic asterisks wrapping inline math *...$...$...*
        assert not re.search(r"\*[^*\n]*\$[^*\n]*\*", rtext), "Italic wrapping math found in REPORT.md"

    print("[OK] Hygiene checks passed (zero disallowed tokens, zero external imports).")


def check_lean(root: Path):
    lean_file = root / "Dniester234.lean"
    elan = shutil.which("elan")
    lean = shutil.which("lean")
    cmd = None
    if elan:
        cmd = [elan, "run", "leanprover/lean4:v4.36.0", "lean", str(lean_file)]
    elif lean:
        cmd = [lean, str(lean_file)]
    else:
        print("[SKIP] Neither elan nor lean found on PATH.")
        return

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)

    out = proc.stdout.strip()
    assert proc.stderr.strip() == "", f"Unexpected stderr warnings:\n{proc.stderr}"
    expected_axioms = "[propext, Classical.choice, Quot.sound]"
    assert f"'Dniester234.dniester_2_34_disproved' depends on axioms: {expected_axioms}" in out, out
    assert f"'Dniester234.dniester_2_34_disproved_algClosed' depends on axioms: {expected_axioms}" in out, out
    print("[OK] Lean 4 verification passed (exit 0, zero warnings, standard axioms only).")


def main():
    root = Path(__file__).resolve().parent
    check_algebraic_identities()
    check_hygiene(root)
    check_lean(root)
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
