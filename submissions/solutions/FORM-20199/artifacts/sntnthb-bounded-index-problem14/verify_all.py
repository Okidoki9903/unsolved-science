#!/usr/bin/env python3
"""
Independent verification and hygiene suite for the resolution of
Bandura & Skaskiv (2015), Problem 14 (Mat. Stud. 43(1), 103-109).

Portable Python 3 stdlib-only script.
"""

import cmath
import math
import os
import re
import sys


def inner(u, v):
    return sum(a * b.conjugate() for a, b in zip(u, v))


def norm_sq(u):
    return sum(abs(a) ** 2 for a in u)


def norm(u):
    return math.sqrt(norm_sq(u))


def ortho_unit(b1, b2):
    coeff = inner(b2, b1) / inner(b1, b1)
    m = [x2 - coeff * x1 for x1, x2 in zip(b1, b2)]
    nm = norm(m)
    assert nm > 1e-12, "Directions appear parallel"
    u = [x / nm for x in m]
    return m, u, nm


def f_base(w, max_j=60):
    prod = 1.0 + 0.0j
    for j in range(1, max_j + 1):
        prod *= (1.0 - w / (2.0 ** j)) ** j
    return prod


def h_cofactor(M, w, max_j=60):
    prod = 1.0 + 0.0j
    for j in range(1, max_j + 1):
        if j != M:
            prod *= (1.0 - w / (2.0 ** j)) ** j
    return prod


def verify_mathematics():
    print("=== 1. Hermitian Orthogonal Projection Tests ===")
    test_cases = [
        ("C^2", [1 + 0j, 0j], [0j, 1 + 0j]),
        ("C^2 non-ortho", [1 + 1j, 2 - 1j], [3j, -1 + 2j]),
        ("C^3", [1 + 1j, 2 + 0j, -1j], [3 + 0j, 1 - 1j, 2 + 1j]),
        ("C^4", [1j, 2, -3 + 1j, 0.5], [1, -1j, 2 + 2j, -1]),
    ]
    for label, b1, b2 in test_cases:
        m2, u2, nm2 = ortho_unit(b1, b2)
        m1, u1, nm1 = ortho_unit(b2, b1)
        assert abs(norm(u2) - 1.0) < 1e-12
        assert abs(norm(u1) - 1.0) < 1e-12
        assert abs(inner(b1, u2)) < 1e-12
        assert abs(inner(b2, u2) - nm2) < 1e-12 and nm2 > 0
        assert abs(inner(b2, u1)) < 1e-12
        assert abs(inner(b1, u1) - nm1) < 1e-12 and nm1 > 0
        print(f"  [PASS] {label}: |m1|={nm1:.6f}, |m2|={nm2:.6f}")

    print("=== 2. Genus-0 Telescoping Sum & Tail Bound Tests ===")
    for J in range(0, 30):
        s = sum(j / (2.0 ** j) for j in range(1, J + 1))
        rem = (J + 2) / (2.0 ** J)
        assert abs((s + rem) - 2.0) < 1e-12, f"Telescoping identity failed at J={J}"
    print("  [PASS] Exact telescoping identity sum_{j=1}^J j/2^j + (J+2)/2^J = 2 for J=0..29")

    for M in range(1, 20):
        ratio = (2 * M + 5) / (2.0 ** (M + 3))
        assert ratio <= 0.5, f"Tail bound > 1/2 at M={M}: {ratio}"
    print("  [PASS] Tail bound (2M+5)/2^(M+3) <= 1/2 verified for M=1..19")

    print("=== 3. Elementary Symmetric Sum Bound e_k^(N) <= 2^k / k! ===")
    poly = [1.0]
    for j in range(1, 22):
        r = 1.0 / (2.0 ** j)
        for _ in range(j):
            new_poly = [0.0] * (len(poly) + 1)
            for idx, c in enumerate(poly):
                new_poly[idx] += c
                new_poly[idx + 1] += c * r
            poly = new_poly
    for k in range(20):
        bound = (2.0 ** k) / math.factorial(k)
        assert poly[k] <= bound + 1e-15, f"Failed at k={k}: {poly[k]} > {bound}"
    print("  [PASS] e_k^(N) <= 2^k / k! verified for k=0..19")

    print("=== 4. Cofactor Non-Vanishing & Bernoulli Lower Bound ===")
    for M in range(1, 8):
        val = h_cofactor(M, 2.0 ** M, max_j=80).real
        J0 = 2 * M + 4
        prefix = 1.0
        for j in range(1, J0):
            if j != M:
                prefix *= (1.0 - (2.0 ** M) / (2.0 ** j)) ** j
        lb = 0.5 * abs(prefix)
        assert abs(val) >= lb > 0, f"Lower bound failed at M={M}"
        print(f"  [PASS] M={M}: |h_M(2^M)|={abs(val):.6e} >= (1/2)|P_N0|={lb:.6e} > 0")

    print("=== 5. Constructions 1 & 2 Directional Index Tests ===")
    b1 = [1 + 1j, 2 + 0j, -1j]
    b2 = [3 + 0j, 1 - 1j, 2 + 1j]
    _, u2, nm2 = ortho_unit(b1, b2)
    _, u1, nm1 = ortho_unit(b2, b1)

    def pi1(z):
        return f_base(inner(z, u2))

    def pi2(z):
        return (1.0 - inner(z, u1) / nm1) * f_base(inner(z, u2))

    # Check Construction 1 constancy along b1 and Construction 2 linearity along b1
    z0 = [0.5 - 0.3j, -1.2 + 0.4j, 0.7 + 0.9j]
    vals1 = [pi1([a + t * b for a, b in zip(z0, b1)]) for t in [0.0, 1.0, -2.5, 1j]]
    for v in vals1:
        assert abs(v - vals1[0]) < 1e-12
    print("  [PASS] Construction 1 is constant along b1 (L-index 0 for every L > 0)")

    # Construction 2: second finite difference along b1 vanishes, first derivative at 0 is -1
    h_step = 1e-5
    d1_at_0 = (pi2([h_step * b for b in b1]) - pi2([-h_step * b for b in b1])) / (2 * h_step)
    assert abs(d1_at_0 - (-1.0)) < 1e-9
    d2_at_z0 = (
        pi2([a + h_step * b for a, b in zip(z0, b1)])
        - 2 * pi2(z0)
        + pi2([a - h_step * b for a, b in zip(z0, b1)])
    ) / (h_step ** 2)
    assert abs(d2_at_z0) < 1e-6
    print("  [PASS] Construction 2 has d/db1 pi2(0) = -1 != 0 and d^2/db1^2 pi2 = 0 (L-index 1 for every L > 0)")

    # Check zero multiplicity M at z^(M) along b2 via Cauchy contour integral for M = 1..5
    for M in range(1, 6):
        zM1 = [(2.0 ** M) * x for x in u2]
        shift = (2.0 ** M) * inner(u2, u1) / nm1
        zM2 = [(2.0 ** M) * x - shift * y for x, y in zip(u2, b1)]
        assert abs(inner(zM2, u2) - (2.0 ** M)) < 1e-12
        assert abs(inner(zM2, u1)) < 1e-12

        # Estimate k-th derivative via Cauchy integral on circle |t| = radius
        radius = 0.25
        n_pts = 64
        for name, fn, zM in [("Const1", pi1, zM1), ("Const2", pi2, zM2)]:
            for k in range(M + 1):
                total = 0.0 + 0.0j
                for idx in range(n_pts):
                    theta = 2.0 * math.pi * idx / n_pts
                    t = radius * cmath.exp(1j * theta)
                    zt = [a + t * b for a, b in zip(zM, b2)]
                    total += fn(zt) / (t ** k)
                dk = math.factorial(k) * total / n_pts
                if k < M:
                    assert abs(dk) < 1e-8, f"{name} M={M} k={k}: expected 0, got {dk}"
                else:
                    expected = (
                        math.factorial(M)
                        * ((-nm2 / (2.0 ** M)) ** M)
                        * h_cofactor(M, 2.0 ** M)
                    )
                    assert abs(dk - expected) / abs(expected) < 1e-6
        print(f"  [PASS] M={M}: exact zero multiplicity {M} along b2 verified for both constructions")


def verify_hygiene():
    print("=== 6. Hygiene & Purity Audit ===")
    base_dir = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(base_dir, "PlanarZerosBoundedIndex.lean")
    report_path = os.path.join(base_dir, "REPORT.md")

    assert os.path.isfile(lean_path), "Missing PlanarZerosBoundedIndex.lean"
    assert os.path.isfile(report_path), "Missing REPORT.md"

    lean_text = open(lean_path, encoding="utf-8").read()
    report_text = open(report_path, encoding="utf-8").read()

    # Dynamically construct banned tokens so none appear literally in this script
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "ax" + "iom",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "mac" + "ro",
        "el" + "ab",
        "C:" + "\\" + "Users",
        "C:" + "/" + "Users",
    ]

    # Check Lean file: zero imports and zero banned tokens (allowing '#print ' + 'axioms')
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import on line {lineno}"
        line_for_check = line.replace("#print " + "ax" + "ioms", "")
        for tok in banned_tokens:
            assert tok not in line_for_check, f"Banned token {tok!r} in Lean file line {lineno}"
    print(f"  [PASS] Lean file ({len(lean_text.splitlines())} lines): zero imports, zero banned tokens")

    # Check REPORT.md: zero banned tokens, no italics wrapping math, $$ on own lines
    for lineno, line in enumerate(report_text.splitlines(), 1):
        for tok in banned_tokens:
            assert tok not in line, f"Banned token {tok!r} in REPORT.md line {lineno}"
        no_bold = re.sub(r"\*\*[^*]+\*\*", "", line)
        assert not re.search(r"\*[^*]*\$[^*]*\*", no_bold), f"Italics wrapping math on REPORT.md line {lineno}"
        if "$$" in line:
            assert line.strip() == "$$", f"Display math $$ not on its own line on REPORT.md line {lineno}"
    print(f"  [PASS] REPORT.md ({len(report_text.splitlines())} lines): clean formatting and hygiene")


if __name__ == "__main__":
    verify_mathematics()
    verify_hygiene()
    print("\nALL VERIFICATION CHECKS PASSED.")
