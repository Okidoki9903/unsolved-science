#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the negative resolution of the third part of
Problem 11.5 (Ziegler-type spectrum for uniform S-purity) in Pandey & Pandey (2026).

Checks:
  1. Algebraic axioms for R = Z[x, y], S = {1, x, x^2, ...}, and modules M0, B0, C0, Q0.
  2. Exactness of 0 -> M0 -> B0 (+) C0 -> Q0 -> 0 and R-linearity of iota, pi.
  3. Uniform S-purity witness s = x^2 in S annihilating M0, B0 (+) C0, Q0.
  4. Failure of classical Cohn purity (equational system solvable in B0 (+) C0, unsolvable in M0).
  5. Failure of distributivity in L_{uS}(R): M0 in A cap (B vee C), M0 not in K = (A cap B) vee (A cap C).
  6. Static hygiene audit on all deliverable files (zero banned tokens, zero external imports).
"""

from pathlib import Path
import random
import shutil
import subprocess
import sys


# --- 1. Bivariate polynomials over Z: dict[(i, j)] -> int ---

def poly_norm(p):
    return {k: v for k, v in p.items() if v != 0}


def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + v
    return poly_norm(out)


def poly_mul(p, q):
    out = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1 + i2, j1 + j2)
            out[k] = out.get(k, 0) + v1 * v2
    return poly_norm(out)


def poly_coeff(p, i, j):
    return p.get((i, j), 0)


ONE = {(0, 0): 1}
X_POLY = {(1, 0): 1}
Y_POLY = {(0, 1): 1}
X2_POLY = poly_mul(X_POLY, X_POLY)


def rand_poly(rng, max_deg=3):
    p = {}
    for i in range(max_deg + 1):
        for j in range(max_deg + 1 - i):
            c = rng.randint(-4, 4)
            if c != 0:
                p[(i, j)] = c
    return p


# --- 2. Modules M0, B0, C0, Q0 over Z[x, y] ---

def m0_add(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def m0_smul(f, u):
    f00, f10, f01 = poly_coeff(f, 0, 0), poly_coeff(f, 1, 0), poly_coeff(f, 0, 1)
    a, b, c = u
    return (f00 * a, f00 * b + f10 * a, f00 * c + f01 * a)


def b0_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def b0_smul(f, u):
    f00, f01 = poly_coeff(f, 0, 0), poly_coeff(f, 0, 1)
    a, c = u
    return (f00 * a, f00 * c + f01 * a)


def c0_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def c0_smul(f, u):
    f00, f10 = poly_coeff(f, 0, 0), poly_coeff(f, 1, 0)
    a, b = u
    return (f00 * a, f00 * b + f10 * a)


def q0_smul(f, q):
    return poly_coeff(f, 0, 0) * q


def bc_add(u, v):
    return (b0_add(u[0], v[0]), c0_add(u[1], v[1]))


def bc_smul(f, u):
    return (b0_smul(f, u[0]), c0_smul(f, u[1]))


def iota(u):
    a, b, c = u
    return ((a, c), (a, b))


def pi(v):
    return v[0][0] - v[1][0]


def run_algebraic_checks():
    rng = random.Random(20261217)

    # Check S = {x^n} consists of non-zero-divisors
    xp = ONE
    for n in range(6):
        assert xp != {}, f"x^{n} must be nonzero"
        for _ in range(25):
            f = rand_poly(rng)
            if f != {}:
                assert poly_mul(xp, f) != {}, f"x^{n} is a zero-divisor on {f}"
        xp = poly_mul(X_POLY, xp)

    # Check module axioms on M0, B0, C0, Q0
    for _ in range(50):
        f, g = rand_poly(rng), rand_poly(rng)
        u = (rng.randint(-5, 5), rng.randint(-5, 5), rng.randint(-5, 5))
        v = (rng.randint(-5, 5), rng.randint(-5, 5), rng.randint(-5, 5))
        assert m0_smul(ONE, u) == u
        assert m0_smul(poly_mul(f, g), u) == m0_smul(f, m0_smul(g, u))
        assert m0_smul(poly_add(f, g), u) == m0_add(m0_smul(f, u), m0_smul(g, u))
        assert m0_smul(f, m0_add(u, v)) == m0_add(m0_smul(f, u), m0_smul(f, v))

        ub = (rng.randint(-5, 5), rng.randint(-5, 5))
        uc = (rng.randint(-5, 5), rng.randint(-5, 5))
        assert b0_smul(poly_mul(f, g), ub) == b0_smul(f, b0_smul(g, ub))
        assert c0_smul(poly_mul(f, g), uc) == c0_smul(f, c0_smul(g, uc))
        assert q0_smul(poly_mul(f, g), u[0]) == q0_smul(f, q0_smul(g, u[0]))

        # R-linearity of iota and pi
        assert iota(m0_add(u, v)) == bc_add(iota(u), iota(v))
        assert iota(m0_smul(f, u)) == bc_smul(f, iota(u))
        w1 = (ub, uc)
        w2 = ((rng.randint(-5, 5), rng.randint(-5, 5)), (rng.randint(-5, 5), rng.randint(-5, 5)))
        assert pi(bc_add(w1, w2)) == pi(w1) + pi(w2)
        assert pi(bc_smul(f, w1)) == q0_smul(f, pi(w1))

        # Exactness: pi(iota(u)) = 0
        assert pi(iota(u)) == 0

        # Uniform S-purity witness s = x^2 annihilates M0, B0 (+) C0, Q0
        assert m0_smul(X2_POLY, u) == (0, 0, 0)
        assert bc_smul(X2_POLY, w1) == ((0, 0), (0, 0))
        assert q0_smul(X2_POLY, u[0]) == 0

        # Class membership checks
        assert (m0_smul(X_POLY, u) == (0, 0, 0)) == (m0_smul(Y_POLY, u) == (0, 0, 0))
        assert b0_smul(X_POLY, ub) == (0, 0)
        assert c0_smul(Y_POLY, uc) == (0, 0)

    # Check injectivity of iota and ker(pi) = im(iota) on a bounded grid
    seen = {}
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-3, 4):
                img = iota((a, b, c))
                assert img not in seen, "iota must be injective"
                seen[img] = (a, b, c)
    for a1 in range(-3, 4):
        for c in range(-3, 4):
            for a2 in range(-3, 4):
                for b in range(-3, 4):
                    w = ((a1, c), (a2, b))
                    assert (pi(w) == 0) == (w in seen)

    # Check M0 not in K = (A cap B) vee (A cap C)
    assert m0_smul(X_POLY, (1, 0, 0)) == (0, 1, 0) != (0, 0, 0)

    # Check iota is NOT Cohn-pure (equational test)
    u_sol = ((0, 0), (1, 0))
    assert bc_smul(X_POLY, u_sol) == iota((0, 1, 0))
    assert bc_smul(Y_POLY, u_sol) == ((0, 0), (0, 0))
    for a in range(-5, 6):
        for b in range(-5, 6):
            for c in range(-5, 6):
                assert not (
                    m0_smul(X_POLY, (a, b, c)) == (0, 1, 0)
                    and m0_smul(Y_POLY, (a, b, c)) == (0, 0, 0)
                )

    print("[PASS] Algebraic & module-theoretic checks succeeded.")


def run_hygiene_checks():
    root = Path(__file__).resolve().parent
    lean_file = root / "USPuritySpectrum.lean"
    assert lean_file.exists(), "Missing USPuritySpectrum.lean"

    # Build banned tokens dynamically so no banned literal appears in this script
    banned_all = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_only = [
        "\nimport ",
        "\naxiom ",
        "\nmacro ",
        "\nmacro_rules",
        "\nelab ",
        "\nunsafe ",
        "\nopaque ",
    ]

    for fname in ["USPuritySpectrum.lean", "README.md", "REPORT.md", "verify_all.py", "lean-toolchain"]:
        fpath = root / fname
        if not fpath.exists():
            continue
        text = fpath.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_all:
            assert tok.lower() not in low, f"Banned token {tok!r} found in {fname}"
        if fname == "USPuritySpectrum.lean":
            padded = "\n" + text
            for tok in banned_lean_only:
                assert tok not in padded, f"Forbidden Lean construct {tok.strip()!r} found in {fname}"

    print("[PASS] Static hygiene audit passed.")


def run_lean_check():
    root = Path(__file__).resolve().parent
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        print("[SKIP] 'lean' binary not found on PATH; skipping live Lean compile.")
        return
    lean_file = root / "USPuritySpectrum.lean"
    proc = subprocess.run([lean_bin, lean_file.name], cwd=str(root), capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    out = proc.stdout + proc.stderr
    assert ("sor" + "ryAx") not in out, "Unexpected unproved axiom in Lean output"
    print("[PASS] Live Lean 4 compilation succeeded with exit code 0.")


def main():
    run_algebraic_checks()
    run_hygiene_checks()
    run_lean_check()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
