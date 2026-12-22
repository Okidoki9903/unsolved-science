#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-20223 Open Problem 18:
Basheer, Ahmad, and Ali (2022), JNFS Vol. 3, No. 2, pp. 37-42, Open Problem 18:
"Find an algorithm to compute exponents in an n-cyclic refined neutrosophic
 field (especially the complex field case)."

Runs:
  1. Static source audit (zero forbidden tokens, zero external imports).
  2. Live Lean 4 (v4.36.0) compilation and axiom audit of OpenProblem18.lean.
  3. Independent algebraic & numerical verification in Python across:
     - Basheer-Ahmad-Ali (2022) p. 38 2-cyclic multiplication example,
     - Universal splitting F_n(I) ≅ F × F[C_n] and binary exponentiation,
     - Spectral DFT diagonalization C_n(I) ≅ C^{n+1} and orthogonal idempotents,
     - Closed-form natural & integer exponentiation (X^m, X^z) and unit criterion,
     - Complex exponential exp(X) vs Taylor series ∑ X^k / k!,
     - Complex scalar exponents X^w and general neutrosophic exponents X^Y,
     - Exact k-th roots in C_n(I),
     - Exact rational arithmetic in Q(i)_4(I) via fractions.Fraction,
     - Sharp characteristic obstruction over F_p when p | n.
"""

from __future__ import annotations

import cmath
import math
import os
import random
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "OpenProblem18.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


# ---------------------------------------------------------------------------
# 1. Static source audit (construct forbidden patterns dynamically)
# ---------------------------------------------------------------------------

def audit_sources() -> None:
    forbidden_exact = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    forbidden_lean_kw = [
        r"\bax" + r"iom\b",
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
    ]
    files_to_check = [
        HERE / name
        for name in ("OpenProblem18.lean", "verify_all.py", "README.md", "REPORT.md")
        if (HERE / name).exists()
    ]
    for path in files_to_check:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in forbidden_exact:
            if tok.lower() in lower:
                raise AssertionError(f"Forbidden token found in {path.name}")
        if path.suffix == ".lean":
            for pat in forbidden_lean_kw:
                if re.search(pat, text):
                    raise AssertionError(f"Forbidden Lean keyword pattern in {path.name}")
            for line in text.splitlines():
                if re.match(r"^\s*import\s+", line):
                    raise AssertionError(f"External import found in {path.name}: {line}")
    print("[PASS] Static source audit (zero forbidden tokens, zero external imports)")


# ---------------------------------------------------------------------------
# 2. Live Lean 4 compilation and axiom audit
# ---------------------------------------------------------------------------

def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if candidate.exists():
        return str(candidate)
    raise RuntimeError("Could not locate Lean 4 executable; set LEAN_BIN or add lean to PATH.")


def verify_lean() -> None:
    assert TOOLCHAIN_FILE.exists(), "lean-toolchain missing"
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc}"

    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE.name)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr/warnings:\n{proc.stderr}")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [line.strip() for line in proc.stdout.splitlines() if "depends on axioms:" in line]
    assert len(axiom_lines) >= 6, f"Expected >= 6 axiom audit lines, got {len(axiom_lines)}"
    for line in axiom_lines:
        m = re.search(r"\[(.*)\]", line)
        assert m is not None, f"Could not parse axiom line: {line}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - allowed_axioms
        assert not extra, f"Non-standard axioms found: {extra} in {line}"
    for line in proc.stdout.splitlines():
        if "warning:" in line.lower() or "error:" in line.lower():
            raise AssertionError(f"Lean warning/error found: {line}")
    print(f"[PASS] Lean 4 compilation (0 errors, 0 warnings, {len(axiom_lines)} standard-axiom theorems)")


# ---------------------------------------------------------------------------
# 3. Independent n-Cyclic Refined Neutrosophic Arithmetic in Python
# ---------------------------------------------------------------------------

def cn_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def cn_mul(x, y):
    n = len(x[1])
    a0, a = x
    b0, b = y
    c0 = a0 * b0
    c = []
    for k in range(n):
        conv = sum(a[j] * b[(k - j) % n] for j in range(n))
        c.append(a0 * b[k] + a[k] * b0 + conv)
    return (c0, c)


def cn_one(n, one=1, zero=0):
    return (one, [zero] * n)


def cn_pow_direct(x, m, one=1, zero=0):
    acc = cn_one(len(x[1]), one=one, zero=zero)
    for _ in range(m):
        acc = cn_mul(acc, x)
    return acc


def cn_to_split(x):
    a0, a = x
    v = [a0 + a[0]] + list(a[1:])
    return (a0, v)


def cn_of_split(p):
    u, v = p
    return (u, [v[0] - u] + list(v[1:]))


def cgr_mul(u, v):
    n = len(u)
    return [sum(u[j] * v[(k - j) % n] for j in range(n)) for k in range(n)]


def cgr_pow_binary(u, m, one=1, zero=0):
    n = len(u)
    if m == 0:
        return [one] + [zero] * (n - 1)
    half = cgr_pow_binary(u, m // 2, one=one, zero=zero)
    sq = cgr_mul(half, half)
    return sq if m % 2 == 0 else cgr_mul(sq, u)


def cn_pow_binary(x, m, one=1, zero=0):
    u, v = cn_to_split(x)
    return cn_of_split((u ** m, cgr_pow_binary(v, m, one=one, zero=zero)))


def cn_dft_complex(x):
    n = len(x[1])
    a0, a = x
    zeta = cmath.exp(2j * math.pi / n)
    mu = [a0 + sum(a[j] * (zeta ** (r * j)) for j in range(n)) for r in range(n)]
    return (a0, mu)


def cn_idft_complex(p):
    u, mu = p
    n = len(mu)
    zeta = cmath.exp(2j * math.pi / n)
    c = []
    for k in range(n):
        s = sum(mu[r] * (zeta ** (-r * k)) for r in range(n)) / n
        c.append((-u + s) if k == 0 else s)
    return (u, c)


def cn_close(x, y, tol=1e-9):
    if abs(x[0] - y[0]) > tol:
        return False
    return all(abs(a - b) <= tol for a, b in zip(x[1], y[1]))


def test_paper_2_cyclic_example() -> None:
    rng = random.Random(20223)
    for _ in range(25):
        a, b, c, m, n1, t = [rng.randint(-7, 7) for _ in range(6)]
        # Index 0 = I_2, Index 1 = I_1
        x = (a, [c, b])
        y = (m, [t, n1])
        xy = cn_mul(x, y)
        assert xy[0] == a * m
        assert xy[1][1] == a * n1 + b * m + b * t + c * n1
        assert xy[1][0] == a * t + b * n1 + c * m + c * t
    print("[PASS] Basheer-Ahmad-Ali (2022) p. 38 2-cyclic multiplication formula")


def test_universal_splitting_and_binary_pow() -> None:
    rng = random.Random(1801)
    for n in (1, 2, 3, 4, 5, 6, 8):
        x = (rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
        y = (rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
        assert cn_of_split(cn_to_split(x)) == x
        sx, sy = cn_to_split(x), cn_to_split(y)
        assert cn_to_split(cn_mul(x, y)) == (sx[0] * sy[0], cgr_mul(sx[1], sy[1]))
        for m in (0, 1, 2, 3, 5, 7):
            assert cn_pow_binary(x, m) == cn_pow_direct(x, m)
    print("[PASS] Universal splitting F_n(I) ≅ F × F[C_n] and binary exponentiation")


def test_complex_spectral_and_analytic_exponents() -> None:
    rng = random.Random(1802)
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 12):
        # Random complex element with well-conditioned spectral coordinates
        x = (
            complex(rng.uniform(1.0, 2.0), rng.uniform(-1.0, 1.0)),
            [complex(rng.uniform(-0.3, 0.3), rng.uniform(-0.3, 0.3)) for _ in range(n)],
        )
        # DFT roundtrip
        spec = cn_dft_complex(x)
        assert cn_close(cn_idft_complex(spec), x, tol=1e-11)

        # Orthogonal idempotents
        e0 = cn_idft_complex((1.0 + 0j, [0j] * n))
        fs = [cn_idft_complex((0j, [1.0 + 0j if s == r else 0j for s in range(n)])) for r in range(n)]
        assert cn_close(cn_mul(e0, e0), e0, tol=1e-11)
        total = e0
        for r in range(n):
            total = cn_add(total, fs[r])
            assert cn_close(cn_mul(e0, fs[r]), (0j, [0j] * n), tol=1e-11)
            for s in range(n):
                expected = fs[r] if r == s else (0j, [0j] * n)
                assert cn_close(cn_mul(fs[r], fs[s]), expected, tol=1e-11)
        assert cn_close(total, cn_one(n, one=1.0 + 0j, zero=0j), tol=1e-11)

        # Natural powers X^m
        for m in (0, 1, 2, 3, 5, 9):
            pow_spec = cn_idft_complex((spec[0] ** m, [v ** m for v in spec[1]]))
            pow_dir = cn_pow_direct(x, m, one=1.0 + 0j, zero=0j)
            assert cn_close(pow_spec, pow_dir, tol=1e-7)

        # Negative powers & unit inverse
        inv_x = cn_idft_complex((1.0 / spec[0], [1.0 / v for v in spec[1]]))
        assert cn_close(cn_mul(x, inv_x), cn_one(n, one=1.0 + 0j, zero=0j), tol=1e-10)
        for z1, z2 in [(-3, 5), (-2, -4), (4, -4)]:
            p1 = cn_idft_complex((spec[0] ** z1, [v ** z1 for v in spec[1]]))
            p2 = cn_idft_complex((spec[0] ** z2, [v ** z2 for v in spec[1]]))
            p12 = cn_idft_complex((spec[0] ** (z1 + z2), [v ** (z1 + z2) for v in spec[1]]))
            assert cn_close(cn_mul(p1, p2), p12, tol=1e-7)

        # Complex exponential exp(x) vs Taylor series ∑ x^k / k!
        exp_spec = cn_idft_complex((cmath.exp(spec[0]), [cmath.exp(v) for v in spec[1]]))
        taylor = (0j, [0j] * n)
        term = cn_one(n, one=1.0 + 0j, zero=0j)
        for k in range(45):
            if k > 0:
                term = cn_mul(term, (x[0] / k, [c / k for c in x[1]]))
            taylor = cn_add(taylor, term)
        assert cn_close(exp_spec, taylor, tol=1e-10)

        # General neutrosophic exponents X^Y = exp(Y * log(X))
        log_x = cn_idft_complex((cmath.log(spec[0]), [cmath.log(v) for v in spec[1]]))
        y1 = (complex(0.4, -0.3), [complex(0.1, -0.05) for _ in range(n)])
        y2 = (complex(-0.2, 0.5), [complex(-0.07, 0.08) for _ in range(n)])

        def npow_c(base_log, exp_y):
            prod = cn_mul(exp_y, base_log)
            sp = cn_dft_complex(prod)
            return cn_idft_complex((cmath.exp(sp[0]), [cmath.exp(v) for v in sp[1]]))

        assert cn_close(npow_c(log_x, cn_add(y1, y2)), cn_mul(npow_c(log_x, y1), npow_c(log_x, y2)), tol=1e-9)
        # Agreement on integer scalar exponent -2
        z_neg2 = (-2.0 + 0j, [0j] * n)
        zpow_neg2 = cn_idft_complex((spec[0] ** (-2), [v ** (-2) for v in spec[1]]))
        assert cn_close(npow_c(log_x, z_neg2), zpow_neg2, tol=1e-9)

        # Exact k-th root verification for k = 3
        k_root = 3
        root_x = cn_idft_complex((spec[0] ** (1.0 / k_root), [v ** (1.0 / k_root) for v in spec[1]]))
        assert cn_close(cn_pow_direct(root_x, k_root, one=1.0 + 0j, zero=0j), x, tol=1e-9)

    print("[PASS] Complex spectral DFT, idempotents, X^m, X^z, exp(X), X^Y, and k-th roots")


def test_exact_gauss_rat_n4() -> None:
    """Exact arithmetic over Q(i)_4(I) with zero rounding error."""
    class G:
        __slots__ = ("re", "im")
        def __init__(self, re, im=Fraction(0)):
            self.re = Fraction(re)
            self.im = Fraction(im)
        def __add__(self, o): return G(self.re + o.re, self.im + o.im)
        def __radd__(self, o): return self if o == 0 else G(o + self.re, self.im)
        def __sub__(self, o): return G(self.re - o.re, self.im - o.im)
        def __neg__(self): return G(-self.re, -self.im)
        def __mul__(self, o): return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
        def __pow__(self, m):
            acc = G(1, 0)
            for _ in range(m):
                acc = acc * self
            return acc
        def __eq__(self, o): return self.re == o.re and self.im == o.im

    zeta = G(0, 1)  # i, primitive 4th root of unity
    n_inv = G(Fraction(1, 4), 0)
    x = (G(2, -1), [G(1, 2), G(-1, 1), G(0, 3), G(2, 0)])

    # Forward DFT
    lam0 = x[0]
    mu = []
    for r in range(4):
        s = x[0]
        for j in range(4):
            s = s + x[1][j] * (zeta ** ((r * j) % 4))
        mu.append(s)

    # Inverse DFT of powers m = 0..6
    for m in range(7):
        u_m = lam0 ** m
        mu_m = [v ** m for v in mu]
        c_spec = []
        for k in range(4):
            s = G(0, 0)
            for r in range(4):
                s = s + mu_m[r] * (zeta ** ((r * (4 - k)) % 4))
            val = n_inv * s
            c_spec.append((-u_m + val) if k == 0 else val)
        pow_spec = (u_m, c_spec)
        pow_dir = cn_pow_direct(x, m, one=G(1, 0), zero=G(0, 0))
        assert pow_spec == pow_dir
    print("[PASS] Exact zero-rounding Q(i)_4(I) spectral exponentiation")


def test_characteristic_obstruction() -> None:
    """Verify (I_{n/p} - I_n)^p = 0 != I_{n/p} - I_n in F_p[I_1..I_n] whenever p | n."""
    for p, n in [(2, 2), (2, 4), (3, 3), (3, 6), (5, 5)]:
        d = n // p
        u = (0, [(-1) % p if k == 0 else (1 if k == d else 0) for k in range(n)])
        assert any(v != 0 for v in u[1])
        acc = cn_one(n)
        for _ in range(p):
            prod = cn_mul(acc, u)
            acc = (prod[0] % p, [v % p for v in prod[1]])
        assert acc == (0, [0] * n), f"Expected nilpotent in char {p}, n={n}"
    print("[PASS] Sharp characteristic obstruction (char F = p | n => nonzero nilpotent)")


def main() -> None:
    audit_sources()
    verify_lean()
    test_paper_2_cyclic_example()
    test_universal_splitting_and_binary_pow()
    test_complex_spectral_and_analytic_exponents()
    test_exact_gauss_rat_n4()
    test_characteristic_obstruction()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
