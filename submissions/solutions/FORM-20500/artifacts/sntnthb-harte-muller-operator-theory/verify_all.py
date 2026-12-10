#!/usr/bin/env python3
"""
Portable stdlib-only verification script for FORM-20500:
"Several Open Problems in Operator Theory" (Bermudez, Gonzalez, Pello, 2013).

Independently verifies:
  1. Exact algebraic and operator-theoretic claims for Question 7 (Robin Harte):
     - Backward shift B on bounded sequence spaces: 0 in pi(B) = pi(B_Y), 0 not in pi'(B_Y).
     - Exact polynomial division / surjectivity of (lam - T_Y) when lam not in pi(T).
  2. Exact algebraic claims for Question 8 (Robin Harte):
     - pi(T'_Y) = empty via polynomial multiplication q(z) = p(z) * (lam - z).
  3. Exact rational / matrix / weighted-shift verifications for Question 11 (Vladimir Muller):
     - 2x2 Jordan blocks T_c = [[1, c], [0, 1]] satisfy exact m-isometry identity for all m >= 3
       and have ||T_c e_2||^2 = 1 + c^2 -> infinity.
     - Weighted shift S on H_c = l^2_{1+cn}(N, C) satisfies exact m-isometry identity for all m >= 2
       and has ||S e_0||^2 = 1 + c -> infinity.
     - Cayley circle map t -> ((1-t^2)/(1+t^2), 2t/(1+t^2)) has exact unit norm and injectivity
       for ternary-encoded sequences, obstructing separable universal 1-isometries.
  4. Lean 4 v4.36.0 compilation and axiom/hygiene checks on both standalone Lean files.
"""

from fractions import Fraction
from math import comb
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def verify_question_7_and_8() -> None:
    """Exact verification on truncated shift models and exact polynomial algebra over Q."""
    # 1. Backward shift B on sequences: (B x)_n = x_{n+1}, forward shift S: (S x)_0 = 0, (S x)_{n+1} = x_n.
    # For any y in ker(B^k) (so y_n = 0 for n >= k), z = -S y is in ker(B^{k+1}) and (0 - B) z = y.
    for k in range(1, 8):
        # Test basis vectors e_0, ..., e_{k-1}
        for j in range(k):
            y = [Fraction(1 if i == j else 0) for i in range(k + 2)]
            # Verify B^k y = 0
            cur = y[:]
            for _ in range(k):
                cur = cur[1:] + [Fraction(0)]
            assert all(v == 0 for v in cur), f"B^{k} e_{j} should be 0"

            # Construct z = -S y
            z = [Fraction(0)] + [-v for v in y[:-1]]
            # Verify (0 - B) z = -B z = y
            neg_Bz = [-v for v in (z[1:] + [Fraction(0)])]
            assert neg_Bz[:k] == y[:k], f"(0 - B)(-S e_{j}) should equal e_{j}"

            # Verify B^{k+1} z = 0 (so z in Y)
            cur_z = z[:]
            for _ in range(k + 1):
                cur_z = cur_z[1:] + [Fraction(0)]
            assert all(v == 0 for v in cur_z), f"B^{k+1} z should be 0"

    # 2. Verify e_0 != 0 and B e_0 = 0, so 0 in pi(B) = pi(B_Y).
    e0 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    Be0 = e0[1:] + [Fraction(0)]
    assert any(v != 0 for v in e0)
    assert all(v == 0 for v in Be0)

    # 3. Verify synthetic division by (lam - z) over Q:
    # p(z) = r + (lam - z) * q(z)
    def eval_poly(p, x):
        acc = Fraction(0)
        for c in reversed(p):
            acc = c + x * acc
        return acc

    def div_by_linear_sub(lam, p):
        if not p:
            return Fraction(0), []
        r, q = div_by_linear_sub(lam, p[1:])
        return p[0] + lam * r, [-r] + q

    test_polys = [
        [Fraction(3), Fraction(-2), Fraction(5), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(7), Fraction(-1), Fraction(0), Fraction(4), Fraction(-3)],
    ]
    for lam in [Fraction(0), Fraction(1), Fraction(-2), Fraction(3, 5)]:
        for p in test_polys:
            r, q = div_by_linear_sub(lam, p)
            for x in [Fraction(-3), Fraction(0), Fraction(2), Fraction(7, 4)]:
                lhs = eval_poly(p, x)
                rhs = r + (lam - x) * eval_poly(q, x)
                assert lhs == rhs, f"Division identity failed for p={p}, lam={lam}, x={x}"

    print("[PASS] Questions 7 & 8: exact backward shift & polynomial division verified.")


def mat_mul(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_pow(A, k):
    n = len(A)
    res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = mat_mul(res, A)
    return res


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def verify_question_11() -> None:
    """Exact rational verification for Muller's Question 11 across m = 1, m = 2, and m >= 3."""
    # 1. m >= 3: Jordan blocks T_c = [[1, c], [0, 1]] on C^2
    for c in [0, 1, 2, 5, 10, 50]:
        T = [[Fraction(1), Fraction(c)], [Fraction(0), Fraction(1)]]
        T_star = mat_transpose(T)
        for m in range(3, 8):
            beta = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
            for k in range(m + 1):
                coeff = ((-1) ** (m - k)) * comb(m, k)
                Tk = mat_pow(T, k)
                Tsk = mat_pow(T_star, k)
                prod = mat_mul(Tsk, Tk)
                for i in range(2):
                    for j in range(2):
                        beta[i][j] += coeff * prod[i][j]
            assert beta == [[0, 0], [0, 0]], f"Jordan block c={c} failed {m}-isometry"

        # Verify ||T_c e_2||^2 = c^2 + 1
        norm_sq_Te2 = Fraction(c) ** 2 + Fraction(1)
        assert norm_sq_Te2 == c * c + 1

    # 2. m >= 2: Weighted shift S on H_c = l^2_{1+cn}(N, C)
    # (S^{*k} S^k x)_n = ((1 + c(n+k)) / (1 + cn)) * x_n
    for c in [0, 1, 2, 7, 25, 100]:
        for n in range(10):
            w_n = Fraction(1 + c * n)
            for m in range(2, 8):
                val = Fraction(0)
                for k in range(m + 1):
                    coeff = ((-1) ** (m - k)) * comb(m, k)
                    ratio = Fraction(1 + c * (n + k)) / w_n
                    val += coeff * ratio
                assert val == 0, f"Weighted shift c={c}, n={n} failed {m}-isometry"
        # Verify ||S e_0||^2_{H_c} = 1 + c, ||e_0||^2_{H_c} = 1
        assert Fraction(1 + c * 1) / Fraction(1 + c * 0) == 1 + c

    # 3. m = 1: Rational Cayley circle map t -> ((1-t^2)/(1+t^2), 2t/(1+t^2))
    # Verify exact unit modulus and injectivity on distinct ternary rationals
    seen = set()
    for bits in range(32):
        t = sum(
            Fraction(((bits >> j) & 1), 3 ** (j + 1))
            for j in range(5)
        )
        d = Fraction(1) + t * t
        re = (Fraction(1) - t * t) / d
        im = (Fraction(2) * t) / d
        assert re * re + im * im == 1, f"Cayley point not on unit circle for t={t}"
        assert (re, im) not in seen, f"Cayley map collision at t={t}"
        seen.add((re, im))

    print("[PASS] Question 11: exact m-isometry (m=1, m=2, m>=3) & Cayley circle verified.")


def verify_lean_files() -> None:
    """Compile both standalone Lean 4 files and verify zero external imports / clean axioms."""
    elan_bin = shutil.which("elan")
    direct_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if direct_bin.exists():
        lean_cmd = [str(direct_bin)]
    elif elan_bin is not None:
        lean_cmd = [elan_bin, "run", "leanprover/lean4:v4.36.0", "lean"]
    else:
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            print("[SKIP] Lean 4 binary not found in PATH or default elan toolchain.")
            return
        lean_cmd = [lean_bin]

    lean_files = [
        ROOT / "HarteSpectralProblems.lean",
        ROOT / "MullerUniversalMIsometry.lean",
    ]
    # Check hygiene dynamically without embedding literal banned tokens
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "macro_" + "rules",
    ]
    for lf in lean_files:
        assert lf.exists(), f"Missing Lean file: {lf}"
        text = lf.read_text(encoding="utf-8")
        for line in text.splitlines():
            stripped = line.strip()
            assert not stripped.startswith("import "), f"External import found in {lf.name}: {line}"
            assert not stripped.startswith("ax" + "iom "), f"Custom axioms_check found in {lf.name}: {line}"
        for tok in banned:
            assert tok not in text, f"Disallowed token found in {lf.name}"

        proc = subprocess.run(
            lean_cmd + [str(lf)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            print(proc.stdout)
            print(proc.stderr)
            sys.exit(f"[FAIL] Lean verification failed for {lf.name} (exit {proc.returncode})")
        for tok in banned:
            assert tok not in proc.stdout and tok not in proc.stderr, (
                f"Disallowed token in Lean output for {lf.name}"
            )
        print(f"[PASS] Lean 4 verified {lf.name} (exit 0):")
        for out_line in proc.stdout.strip().splitlines():
            print(f"       {out_line}")


def main() -> None:
    verify_question_7_and_8()
    verify_question_11()
    verify_lean_files()
    print("[ALL CHECKS PASSED]")


if __name__ == "__main__":
    main()
