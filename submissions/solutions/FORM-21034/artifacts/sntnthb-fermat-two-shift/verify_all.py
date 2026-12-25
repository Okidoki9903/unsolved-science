#!/usr/bin/env python3
"""
Standalone stdlib-only verification script for FORM-21034 (arXiv:2502.02940):
  1. Hygiene check on FermatTwoShiftClassification.lean (zero imports, zero banned tokens).
  2. Direct Lean 4 (v4.36.0) compilation + #print axioms audit on all exported theorems.
  3. Exact algebraic verification in Z[zeta_12] and Laurent polynomial ring Z[zeta_12][q, q^-1].
  4. Numerical complex-plane verification of the explicit transcendental entire counterexample
     f(z) = exp(-i*pi*z/6) + 2*exp(i*pi*z/2) - 2*exp(7*i*pi*z/6)
     to Theorem 3.2(I) of Mandal, Biswas, and Guin (arXiv:2502.02940), including its
     infinitely many simple zeros and non-entire meromorphic shift ratio f(z+1)/f(z).
"""

import cmath
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "FermatTwoShiftClassification.lean"

EXPORTED_THEOREMS = [
    "FermatTwoShift.fermat_two_shift_period3_sq",
    "FermatTwoShift.fermat_two_shift_period6_sq",
    "FermatTwoShift.eigenspace_sum_identity",
    "FermatTwoShift.fermat_eigenspace_identity",
    "FermatTwoShift.fermat_eigenspace_solution",
    "FermatTwoShift.fermat_eigenspace_classification",
    "FermatTwoShift.counterexample_family_satisfies_fermat",
    "FermatTwoShift.counterexample_satisfies_fermat",
    "FermatTwoShift.counterexample_nonconstant_ratio_witness",
    "FermatTwoShift.counterexample_refutes_theorem_3_2_I",
    "FermatTwoShift.Z12.theorem_3_2_I_refuted_in_Z12",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Could not locate Lean 4 executable")


def check_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()
    # Zero external imports
    for idx, line in enumerate(lines, 1):
        if re.match(r"^\s*import\s+", line):
            raise AssertionError(f"Forbidden import at line {idx}: {line}")
    # Zero banned tokens anywhere in the file
    banned_words = [
        "sor" + "ry",
        "ad" + "mit",
        "ax" + "iom",
        "native_" + "decide",
        "#ev" + "al",
        "un" + "safe",
        "implemented_" + "by",
    ]
    for tok in banned_words:
        if re.search(rf"\b{re.escape(tok)}\b" if tok[0].isalpha() else re.escape(tok), text):
            raise AssertionError(f"Banned token detected in {LEAN_FILE.name}: {tok}")
    print(f"[PASS] Hygiene check passed ({len(lines)} lines, 0 imports, 0 banned tokens)")


def check_lean_and_axioms() -> None:
    lean = find_lean()
    # 1. Direct compilation (0 warnings, 0 errors)
    res = subprocess.run([lean, str(LEAN_FILE)], capture_output=True, text=True)
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise AssertionError(
            f"Lean compilation failed or produced warnings:\nrc={res.returncode}\n"
            f"stdout={res.stdout}\nstderr={res.stderr}"
        )
    print(f"[PASS] Lean 4 direct compilation passed (exit 0, 0 warnings)")

    # 2. Axiom audit
    src = LEAN_FILE.read_text(encoding="utf-8")
    audit_code = src + "\n" + "\n".join(f"#print axioms {t}" for t in EXPORTED_THEOREMS) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tmp:
        tmp.write(audit_code)
        tmp_path = tmp.name
    try:
        ares = subprocess.run([lean, tmp_path], capture_output=True, text=True)
        if ares.returncode != 0:
            raise AssertionError(f"Axiom audit failed:\n{ares.stdout}\n{ares.stderr}")
        out_lines = [ln.strip() for ln in ares.stdout.splitlines() if ln.strip()]
        assert len(out_lines) == len(EXPORTED_THEOREMS), (
            f"Expected {len(EXPORTED_THEOREMS)} axiom lines, got {len(out_lines)}:\n{ares.stdout}"
        )
        for thm, ln in zip(EXPORTED_THEOREMS, out_lines):
            if "does not depend on any axioms" in ln:
                axioms = set()
            else:
                m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
                if not m:
                    raise AssertionError(f"Unexpected axiom output for {thm}: {ln}")
                axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            disallowed = axioms - ALLOWED_AXIOMS
            if disallowed:
                raise AssertionError(f"Disallowed axioms for {thm}: {disallowed}")
        print(f"[PASS] Axiom audit passed on all {len(EXPORTED_THEOREMS)} exported theorems")
    finally:
        os.unlink(tmp_path)


# Exact arithmetic in Z[zeta_12] = Z[x] / (x^4 - x^2 + 1)
class Z12:
    __slots__ = ("c0", "c1", "c2", "c3")

    def __init__(self, c0: int, c1: int = 0, c2: int = 0, c3: int = 0):
        self.c0, self.c1, self.c2, self.c3 = c0, c1, c2, c3

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Z12) and (self.c0, self.c1, self.c2, self.c3) == (
            other.c0, other.c1, other.c2, other.c3
        )

    def __add__(self, o: "Z12") -> "Z12":
        return Z12(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2, self.c3 + o.c3)

    def __sub__(self, o: "Z12") -> "Z12":
        return Z12(self.c0 - o.c0, self.c1 - o.c1, self.c2 - o.c2, self.c3 - o.c3)

    def __neg__(self) -> "Z12":
        return Z12(-self.c0, -self.c1, -self.c2, -self.c3)

    def __mul__(self, o: "Z12") -> "Z12":
        d0 = self.c0 * o.c0
        d1 = self.c0 * o.c1 + self.c1 * o.c0
        d2 = self.c0 * o.c2 + self.c1 * o.c1 + self.c2 * o.c0
        d3 = self.c0 * o.c3 + self.c1 * o.c2 + self.c2 * o.c1 + self.c3 * o.c0
        d4 = self.c1 * o.c3 + self.c2 * o.c2 + self.c3 * o.c1
        d5 = self.c2 * o.c3 + self.c3 * o.c2
        d6 = self.c3 * o.c3
        return Z12(d0 - d4 - d6, d1 - d5, d2 + d4, d3 + d5)

    def __pow__(self, n: int) -> "Z12":
        assert n >= 0
        res = Z12(1)
        for _ in range(n):
            res = res * self
        return res

    def __repr__(self) -> str:
        return f"Z12({self.c0}, {self.c1}, {self.c2}, {self.c3})"


def laurent_mul(p: dict[int, Z12], q: dict[int, Z12]) -> dict[int, Z12]:
    out: dict[int, Z12] = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = e1 + e2
            out[e] = out.get(e, Z12(0)) + c1 * c2
    return {e: c for e, c in out.items() if c != Z12(0)}


def laurent_add(p: dict[int, Z12], q: dict[int, Z12]) -> dict[int, Z12]:
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, Z12(0)) + c
    return {e: c for e, c in out.items() if c != Z12(0)}


def laurent_sub(p: dict[int, Z12], q: dict[int, Z12]) -> dict[int, Z12]:
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, Z12(0)) - c
    return {e: c for e, c in out.items() if c != Z12(0)}


def laurent_shift(p: dict[int, Z12], factor: Z12, factor_inv: Z12) -> dict[int, Z12]:
    out: dict[int, Z12] = {}
    for e, c in p.items():
        s = factor ** e if e >= 0 else factor_inv ** (-e)
        val = c * s
        if val != Z12(0):
            out[e] = val
    return out


def check_exact_algebra() -> None:
    zeta = Z12(0, 1, 0, 0)
    zinv = -(zeta ** 5)
    assert zeta ** 4 + Z12(1) == zeta ** 2
    assert zeta ** 6 == Z12(-1)
    assert zeta * zinv == Z12(1)
    assert zeta ** 2 + zinv ** 2 == Z12(1)

    # Exact Laurent polynomial identity for the 2-parameter family b^2 + 2*a*d = 0
    for (a, b, d) in [(1, 2, -2), (2, 4, -4), (1, -2, -2), (3, 6, -6), (2, 6, -9)]:
        assert b * b + 2 * a * d == 0
        F = {-1: Z12(a), 3: Z12(b), 7: Z12(d)}
        Fp = laurent_shift(F, zeta, zinv)
        Fm = laurent_shift(F, zinv, zeta)
        diff = laurent_sub(laurent_add(laurent_mul(Fp, Fp), laurent_mul(Fm, Fm)), laurent_mul(F, F))
        assert diff == {}, f"Non-zero Laurent residual for {(a, b, d)}: {diff}"

    # Exact witness: zeta^2 * (zeta^4 - zeta^8 + 2) * (f(1)^2 - f(0)*f(2)) = -42
    def eval_F(q: Z12, qinv: Z12) -> Z12:
        return qinv + Z12(2) * (q ** 3) - Z12(2) * (q ** 7)

    f0 = eval_F(Z12(1), Z12(1))
    f1 = eval_F(zeta, zinv)
    f2 = eval_F(zeta ** 2, zinv ** 2)
    assert f0 == Z12(1)
    delta = (zeta ** 4) - (zeta ** 8)
    witness = (zeta ** 2) * (delta + Z12(2)) * (f1 * f1 - f0 * f2)
    assert witness == Z12(-42), f"Unexpected witness: {witness}"
    assert f1 * f1 != f0 * f2
    print("[PASS] Exact Z[zeta_12] and Laurent polynomial identities verified")


def check_complex_counterexample() -> None:
    def f(z: complex) -> complex:
        return cmath.exp(-1j * math.pi * z / 6.0) * (
            1.0 + 2.0 * cmath.exp(2j * math.pi * z / 3.0) - 2.0 * cmath.exp(4j * math.pi * z / 3.0)
        )

    # 1. Functional equation & 3-step anti-periodicity across complex grid
    pts = [
        complex(x, y)
        for x in [-2.5, -1.0, 0.0, 0.37, 1.0, 2.0, 3.14]
        for y in [-1.5, -0.4, 0.0, 0.7, 1.8]
    ]
    max_rel = 0.0
    max_p3 = 0.0
    for z in pts:
        lhs = f(z + 1) ** 2 + f(z - 1) ** 2
        rhs = f(z) ** 2
        max_rel = max(max_rel, abs(lhs - rhs) / max(1.0, abs(rhs)))
        p3 = abs(f(z + 3) + 1j * f(z)) / max(1.0, abs(f(z)))
        max_p3 = max(max_p3, p3)
    assert max_rel < 1e-13, f"Functional equation error too large: {max_rel}"
    assert max_p3 < 1e-13, f"3-step anti-periodicity error too large: {max_p3}"

    # 2. Infinitely many zeros of f(z) that are NOT zeros of f(z+1), proving f(z+1)/f(z) is non-entire
    roots_x = [(1.0 + math.sqrt(3.0)) / 2.0, (1.0 - math.sqrt(3.0)) / 2.0]
    for x0 in roots_x:
        z_base = cmath.log(x0) / (2j * math.pi / 3.0)
        for k in range(-3, 4):
            zk = z_base + 3 * k
            assert abs(f(zk)) < 1e-13, f"Expected zero at {zk}, got {f(zk)}"
            assert abs(f(zk + 1)) > 0.5, f"Expected non-zero f(zk+1) at {zk}, got {f(zk + 1)}"

    # 3. Non-constant shift ratio
    r0 = f(1) / f(0)
    r1 = f(2) / f(1)
    assert abs(r0 - r1) > 4.0

    # 4. Second counterexample constants (infinite order, hyper-order < 1 with constant ratios)
    N = (math.sqrt(5.0) - 1.0) / 2.0
    M = math.sqrt(N)
    assert abs(M * M + N * N - 1.0) < 1e-15
    assert abs(M * M - N) < 1e-15

    print(
        f"[PASS] Complex-plane verification passed "
        f"(max_rel={max_rel:.2e}, max_p3={max_p3:.2e}, |r0-r1|={abs(r0-r1):.4f})"
    )


def main() -> int:
    check_hygiene()
    check_lean_and_axioms()
    check_exact_algebra()
    check_complex_counterexample()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
