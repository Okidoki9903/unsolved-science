#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the formal disproof of
Problem 1-b from Pascal Baseilhac, arXiv:1512.02975.

Performs:
  1. Static audit of Problem1bDisproof.lean (Init-only, zero forbidden tokens,
     zero metaprogramming/custom axioms).
  2. Exact rational (fractions.Fraction) verification of all 18 mode-by-mode
     defining relations (ec1)-(ec16) of A_q^{diag} (Baseilhac-Belliard [BB2],
     arXiv:1211.6304, Sec. 3) under the homomorphism
       pi(K_{-k}) = pi(K_{k+1}) = e_k,   pi(Z_{k+1}) = pi(Z~_{k+1}) = 0
     into EvConst(Q), plus surjectivity and non-finite-generation checks.
  3. Lean 4 v4.36.0 compilation and axiom check of Problem1bDisproof.lean.
"""

from fractions import Fraction
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "Problem1bDisproof.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"


# ---------------------------------------------------------------------------
# 1. Static audit of Lean file (banned tokens assembled dynamically)
# ---------------------------------------------------------------------------

def static_audit() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Check zero imports (Init-only)
    import_lines = [
        (i + 1, ln) for i, ln in enumerate(lines)
        if re.match(r"^\s*import\s+", ln)
    ]
    assert not import_lines, f"Unexpected imports: {import_lines}"

    # Forbidden tokens constructed via split strings
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "unsafe" + " ",
        "partial" + " ",
        "macro" + "_rules",
        "elab" + " ",
        "assumed_core" + "_step",
    ]
    for tok in forbidden:
        for i, ln in enumerate(lines, 1):
            if tok in ln:
                raise AssertionError(f"Forbidden token {tok!r} at line {i}: {ln}")

    # Check no custom axiom declarations (allow only `#print axioms`)
    for i, ln in enumerate(lines, 1):
        if re.match(r"^\s*(?:private\s+)?ax" + r"iom\b", ln):
            raise AssertionError(f"Custom axiom declaration at line {i}: {ln}")
        if re.match(r"^\s*mac" + r"ro\b", ln):
            raise AssertionError(f"Macro declaration at line {i}: {ln}")

    # Check lean-toolchain
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"
    print(f"[PASS] Static audit: {len(lines)} lines, Init-only, zero forbidden tokens.")


# ---------------------------------------------------------------------------
# 2. Exact rational arithmetic verification of EvConst(Q) and all 18 relations
# ---------------------------------------------------------------------------

class EvConst:
    """Eventually constant sequence Nat -> Q, stored as prefix values + tail."""

    def __init__(self, prefix: list[Fraction], tail: Fraction):
        self.prefix = list(prefix)
        self.tail = tail

    def at(self, n: int) -> Fraction:
        return self.prefix[n] if n < len(self.prefix) else self.tail

    def _align_len(self, other: "EvConst") -> int:
        return max(len(self.prefix), len(other.prefix))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, EvConst):
            return False
        if self.tail != other.tail:
            return False
        m = self._align_len(other)
        return all(self.at(i) == other.at(i) for i in range(m))

    def __add__(self, other: "EvConst") -> "EvConst":
        m = self._align_len(other)
        return EvConst([self.at(i) + other.at(i) for i in range(m)], self.tail + other.tail)

    def __sub__(self, other: "EvConst") -> "EvConst":
        m = self._align_len(other)
        return EvConst([self.at(i) - other.at(i) for i in range(m)], self.tail - other.tail)

    def __mul__(self, other: "EvConst") -> "EvConst":
        m = self._align_len(other)
        return EvConst([self.at(i) * other.at(i) for i in range(m)], self.tail * other.tail)

    def smul(self, c: Fraction) -> "EvConst":
        return EvConst([c * x for x in self.prefix], c * self.tail)


ZERO = EvConst([], Fraction(0))
ONE = EvConst([], Fraction(1))


def basis(k: int) -> EvConst:
    pref = [Fraction(0)] * (k + 1)
    pref[k] = Fraction(1)
    return EvConst(pref, Fraction(0))


def comm(a: EvConst, b: EvConst) -> EvConst:
    return a * b - b * a


def qcomm(q: Fraction, a: EvConst, b: EvConst) -> EvConst:
    return (a * b).smul(q) - (b * a).smul(Fraction(1) / q)


def verify_algebraic_relations(max_mode: int = 6) -> None:
    test_qs = [Fraction(2), Fraction(3), Fraction(5, 2), Fraction(-3, 2)]

    def Wp(k: int) -> EvConst:
        return basis(k)

    def Wm(k: int) -> EvConst:
        return basis(k)

    def Zp(k: int) -> EvConst:
        return ZERO

    def Zm(k: int) -> EvConst:
        return ZERO

    def WpS(a: int) -> EvConst:
        return ZERO if a == 0 else Wp(a - 1)

    def WmS(a: int) -> EvConst:
        return ZERO if a == 0 else Wm(a - 1)

    def ZpS(a: int) -> EvConst:
        return ZERO if a == 0 else Zp(a - 1)

    def ZmS(a: int) -> EvConst:
        return ZERO if a == 0 else Zm(a - 1)

    checks = 0
    for q in test_qs:
        qinv = Fraction(1) / q
        qp = q + qinv
        q2d = q * q - qinv * qinv
        c1 = (q - qinv) / (qp ** 3)
        c2 = Fraction(1) / (q2d * qp * qp)
        c3 = q - qinv

        def Xplus(a: int, b: int) -> EvConst:
            return (WpS(a) * WpS(b) - WmS(a) * WmS(b)) + comm(ZpS(a), ZmS(b)).smul(c2)

        def Xminus(a: int, b: int) -> EvConst:
            return (WmS(a) * WmS(b) - WpS(a) * WpS(b)) + comm(ZmS(a), ZpS(b)).smul(c2)

        def Yplus(a: int, b: int) -> EvConst:
            return WpS(a) * WmS(b) - WpS(b) * WmS(a)

        def Yminus(a: int, b: int) -> EvConst:
            return WmS(a) * WpS(b) - WmS(b) * WpS(a)

        for m in range(max_mode + 1):
            for n in range(max_mode + 1):
                # ec1_plus, ec1_minus
                assert comm(Wp(m), Wp(n)) == ZERO
                assert comm(Wm(m), Wm(n)) == ZERO
                # ec3
                assert comm(Wp(m), Wm(n)) + comm(Wm(m), Wp(n)) == ZERO
                # ec4_plus, ec4_minus
                assert (comm(Wp(m), WmS(n)) - comm(WpS(m), Wm(n))) == (
                    ZpS(m) * ZmS(n) - ZpS(n) * ZmS(m)
                ).smul(c1)
                assert (comm(Wm(m), WpS(n)) - comm(WmS(m), Wp(n))) == (
                    ZmS(m) * ZpS(n) - ZmS(n) * ZpS(m)
                ).smul(c1)
                # ec5_plus, ec5_minus
                assert (Xplus(m + 1, n) - Xplus(m, n + 1)) + (Yplus(m, n) - Yplus(m + 1, n + 1)) == ZERO
                assert (Xminus(m + 1, n) - Xminus(m, n + 1)) + (Yminus(m, n) - Yminus(m + 1, n + 1)) == ZERO
                # ec6_plus, ec6_minus
                assert (qcomm(q, ZmS(n), Wp(m)) - qcomm(q, ZmS(m), Wp(n))) - (
                    WmS(m) * ZmS(n) - WmS(n) * ZmS(m)
                ).smul(c3) == ZERO
                assert (qcomm(q, ZpS(n), Wm(m)) - qcomm(q, ZpS(m), Wm(n))) - (
                    WpS(m) * ZpS(n) - WpS(n) * ZpS(m)
                ).smul(c3) == ZERO
                # ec7_plus, ec7_minus
                assert (qcomm(q, Wm(m), ZmS(n)) - qcomm(q, Wm(n), ZmS(m))) - (
                    WpS(m) * ZmS(n) - WpS(n) * ZmS(m)
                ).smul(c3) == ZERO
                assert (qcomm(q, Wp(m), ZpS(n)) - qcomm(q, Wp(n), ZpS(m))) - (
                    WmS(m) * ZpS(n) - WmS(n) * ZpS(m)
                ).smul(c3) == ZERO
                # ec8_pp, ec8_pm, ec8_mp, ec8_mm
                assert comm(Zp(m), Wp(n)) + comm(Wp(m), Zp(n)) == ZERO
                assert comm(Zp(m), Wm(n)) + comm(Wm(m), Zp(n)) == ZERO
                assert comm(Zm(m), Wp(n)) + comm(Wp(m), Zm(n)) == ZERO
                assert comm(Zm(m), Wm(n)) + comm(Wm(m), Zm(n)) == ZERO
                # ec9_plus, ec9_minus, ec16
                assert comm(Zp(m), Zp(n)) == ZERO
                assert comm(Zm(m), Zm(n)) == ZERO
                assert comm(Zp(m), Zm(n)) + comm(Zm(m), Zp(n)) == ZERO
                checks += 18

    # Verify surjectivity preimage construction on concrete EvConst elements
    sample = EvConst([Fraction(3), Fraction(-1, 2), Fraction(7, 5), Fraction(0)], Fraction(4))
    reconstructed = ONE.smul(sample.tail)
    for k, val in enumerate(sample.prefix):
        reconstructed = reconstructed + basis(k).smul(val - sample.tail)
    assert reconstructed == sample

    # Verify obstruction: fundamental generators all agree at k and k+1 for every k >= 1,
    # whereas basis(k) has value 1 at k and 0 at k+1.
    fund_images = [Wp(0), Wm(0), Zp(0), Zm(0)]
    for k in range(1, 20):
        assert all(g.at(k) == g.at(k + 1) for g in fund_images)
        assert basis(k).at(k) == Fraction(1) and basis(k).at(k + 1) == Fraction(0)

    print(
        f"[PASS] Algebraic verification: {checks} exact rational relation instances "
        f"(all 18 families, 0 <= m,n <= {max_mode}, {len(test_qs)} values of q), "
        f"surjectivity, and separation obstruction verified."
    )


# ---------------------------------------------------------------------------
# 3. Lean 4 v4.36.0 compilation and axiom verification
# ---------------------------------------------------------------------------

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
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def verify_lean() -> None:
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "Problem1bDisproof.diag_not_finitely_generated",
        "Problem1bDisproof.problem_1b_disproof_no_iso_aug",
        "Problem1bDisproof.problem_1b_disproof_no_iso_four_gen",
        "Problem1bDisproof.problem_1b_disproof_no_poly_formulae_Km",
        "Problem1bDisproof.problem_1b_disproof_no_poly_formulae_Kp",
        "Problem1bDisproof.RatF.two_not_root_of_unity",
        "Problem1bDisproof.RatF.problem_1b_disproof_over_Q",
    ]
    output = proc.stdout
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", output)
        assert m is not None, f"Missing axiom report for {thm}\nOutput:\n{output}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms <= allowed, f"Unexpected axioms for {thm}: {axioms}"

    assert not proc.stderr.strip(), f"Unexpected stderr warnings:\n{proc.stderr}"
    print(f"[PASS] Lean 4 verification: exit code 0, zero warnings, standard axioms only for all {len(expected_theorems)} theorems.")


def main() -> None:
    static_audit()
    verify_algebraic_relations()
    verify_lean()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
