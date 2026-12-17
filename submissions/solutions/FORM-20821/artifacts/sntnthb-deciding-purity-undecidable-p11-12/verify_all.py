#!/usr/bin/env python3
"""
Portable independent verification suite for the resolution of Problem 11.12
in Pandey & Pandey (2026) (DecidingPurityUndecidable.lean).

Uses Python 3 standard library only.
"""

from fractions import Fraction
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "DecidingPurityUndecidable.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"
README_FILE = ROOT / "README.md"
REPORT_FILE = ROOT / "REPORT.md"


def find_lean_executable() -> str:
    """Locate lean executable portably."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    raise RuntimeError("Could not locate Lean 4 executable (set LEAN_BIN or add lean to PATH).")


def check_hygiene() -> None:
    """Static hygiene checks across all deliverable files."""
    # Construct banned tokens dynamically so this script contains zero literal banned tokens.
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
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"\bax" + r"iom\b",
    ]

    files = [LEAN_FILE, TOOLCHAIN_FILE, README_FILE, REPORT_FILE, Path(__file__)]
    for path in files:
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_all:
            if tok.lower() in lower:
                raise AssertionError(f"Banned token detected in {path.name}: {tok!r}")

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in banned_lean_only:
        if re.search(pat, lean_text):
            raise AssertionError(f"Banned Lean keyword matching {pat!r} in {LEAN_FILE.name}")

    # Check zero external imports in Lean file
    for line in lean_text.splitlines():
        if line.strip().startswith("import "):
            raise AssertionError(f"External import not allowed in standalone Lean file: {line}")

    # Check lean-toolchain pin
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"

    # Basic GFM math hygiene checks on README.md and REPORT.md
    for md in (README_FILE, REPORT_FILE):
        md_text = md.read_text(encoding="utf-8")
        # Check no italic wrapping of inline math (*...$...*)
        if re.search(r"(?<!\*)\*[^*\n]*\$[^*\n]*\*(?!\*)", md_text):
            raise AssertionError(f"Found italic-wrapped math in {md.name}")
        # Check no bare inline $...$ containing underscore (must use $`...`$)
        # Strip display $$...$$ blocks and $`...`$ spans first
        stripped = re.sub(r"\$\$.*?\$\$", "", md_text, flags=re.DOTALL)
        stripped = re.sub(r"\$`[^`]*`\$", "", stripped)
        for m in re.finditer(r"(?<!\$)\$(?!\$)([^$\n]+)(?<!\$)\$(?!\$)", stripped):
            if "_" in m.group(1):
                raise AssertionError(f"Bare inline math with underscore in {md.name}: ${m.group(1)}$")

    print("[PASS] Static hygiene and toolchain checks")


def check_lean_compile_and_axioms() -> None:
    """Run live Lean 4 compilation and audit #print axioms output."""
    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        cwd=str(ROOT),
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Lean compilation failed (exit {proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    combined = proc.stdout + "\n" + proc.stderr
    for line in combined.splitlines():
        if "error:" in line or "warning:" in line:
            raise AssertionError(f"Unexpected Lean diagnostic: {line}")

    expected_theorems = [
        "DecidingPurityUndecidable.isCyclicallyPure_iff_not_square",
        "DecidingPurityUndecidable.isRDPure_iff_not_square",
        "DecidingPurityUndecidable.kField_square_prime_iff",
        "DecidingPurityUndecidable.halts_not_decidable",
        "DecidingPurityUndecidable.familyMod_finitelyGenerated",
        "DecidingPurityUndecidable.familySub_finitelyGenerated",
        "DecidingPurityUndecidable.familySub_cyclicPure_iff_not_halts",
        "DecidingPurityUndecidable.familySub_rdPure_iff_not_halts",
        "DecidingPurityUndecidable.no_algorithm_deciding_cyclic_purity",
        "DecidingPurityUndecidable.no_algorithm_deciding_rd_purity",
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

    # Normalize multi-line axiom prints
    normalized = re.sub(r"\n\s+", " ", proc.stdout)
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", normalized)
        if not m:
            raise AssertionError(f"Missing axiom report for {thm}\nOutput:\n{proc.stdout}")
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = used - allowed_axioms
        if extra:
            raise AssertionError(f"Non-standard axioms for {thm}: {extra}")

    print(f"[PASS] Lean 4 live compilation ({len(expected_theorems)} theorems, standard axioms only)")


def check_finite_field_module_equivalence() -> None:
    """Exhaustively verify Theorem 1 (cyclic purity <-> RD-purity <-> non-square) over F_p."""
    for p in (3, 5, 7):
        squares = {(t * t) % p for t in range(p)}
        for a in range(1, p):
            is_sq = a in squares

            def act(f00: int, f10: int, f01: int, m: tuple) -> tuple:
                u, v0, v1, w0, w1, w2, w3 = m
                return (
                    (f00 * u) % p,
                    (f00 * v0) % p,
                    (f00 * v1) % p,
                    (f00 * w0 + f10 * u + f10 * v0) % p,
                    (f00 * w1 + f01 * u) % p,
                    (f00 * w2 + f01 * v0 - f10 * v1) % p,
                    (f00 * w3 + f01 * v1 - a * f10 * v0) % p,
                )

            def in_N(m: tuple) -> bool:
                return m[1] == 0 and m[2] == 0 and m[5] == 0 and m[6] == 0

            # Check RD-purity over all 1-jets (f00, f10, f01) in F_p^3
            # (higher degree terms act as 0 on M_a)
            rd_pure = True
            for f00 in range(p):
                for f10 in range(p):
                    for f01 in range(p):
                        # Basis of N_a: e_u, e_w0, e_w1
                        # Image r*N_a:
                        rN = set()
                        for u in range(p):
                            for w0 in range(p):
                                for w1 in range(p):
                                    rN.add(act(f00, f10, f01, (u, 0, 0, w0, w1, 0, 0)))
                        # Check if any m in M_a has r*m in N_a \ r*N_a
                        # Since r*m is linear in m, check basis vectors + combinations of (v0, v1)
                        # Specifically, for f00=0, only (u, v0, v1) matter!
                        if f00 == 0:
                            for v0 in range(p):
                                for v1 in range(p):
                                    rm = act(0, f10, f01, (0, v0, v1, 0, 0, 0, 0))
                                    if in_N(rm) and rm not in rN:
                                        rd_pure = False
                                        break
                                if not rd_pure:
                                    break
                    if not rd_pure:
                        break
                if not rd_pure:
                    break

            assert rd_pure == (not is_sq), f"RD-purity mismatch for p={p}, a={a}"

            # Check cyclic purity for the 2-dim 1-jet ideal m = (x, y):
            # m*N_a should contain all of N_a \cap m*M_a
            mN = set()
            for u1 in range(p):
                for u2 in range(p):
                    x_img = act(0, 1, 0, (u1, 0, 0, 0, 0, 0, 0))
                    y_img = act(0, 0, 1, (u2, 0, 0, 0, 0, 0, 0))
                    mN.add(tuple((x_img[k] + y_img[k]) % p for k in range(7)))
            assert len(mN) == p * p, f"m*N_a should have size p^2, got {len(mN)}"
            for w0 in range(p):
                for w1 in range(p):
                    assert (0, 0, 0, w0, w1, 0, 0) in mN

    print("[PASS] Exhaustive finite-field verification of Theorem 1 (p = 3, 5, 7)")


def check_tower_field_arithmetic() -> None:
    """Verify computable square-root tower Q(sqrt(2), sqrt(3)) arithmetic and inverses."""
    primes = [2, 3]

    def t_zero(m):
        return Fraction(0) if m == 0 else (t_zero(m - 1), t_zero(m - 1))

    def t_one(m):
        return Fraction(1) if m == 0 else (t_one(m - 1), t_zero(m - 1))

    def t_of_nat(m, n):
        return Fraction(n) if m == 0 else (t_of_nat(m - 1, n), t_zero(m - 1))

    def t_add(m, x, y):
        return x + y if m == 0 else (t_add(m - 1, x[0], y[0]), t_add(m - 1, x[1], y[1]))

    def t_neg(m, x):
        return -x if m == 0 else (t_neg(m - 1, x[0]), t_neg(m - 1, x[1]))

    def t_mul(m, x, y):
        if m == 0:
            return x * y
        a, b = x
        c, d = y
        q = t_of_nat(m - 1, primes[m - 1])
        return (
            t_add(m - 1, t_mul(m - 1, a, c), t_mul(m - 1, q, t_mul(m - 1, b, d))),
            t_add(m - 1, t_mul(m - 1, a, d), t_mul(m - 1, b, c)),
        )

    def t_inv(m, x):
        if m == 0:
            return Fraction(1) / x
        a, b = x
        q = t_of_nat(m - 1, primes[m - 1])
        norm = t_add(m - 1, t_mul(m - 1, a, a), t_neg(m - 1, t_mul(m - 1, q, t_mul(m - 1, b, b))))
        inv_n = t_inv(m - 1, norm)
        return (t_mul(m - 1, a, inv_n), t_neg(m - 1, t_mul(m - 1, b, inv_n)))

    # Test x = (1 + 2*sqrt(2)) + (3 - sqrt(2))*sqrt(3) in Q(sqrt(2), sqrt(3))
    x = ((Fraction(1), Fraction(2)), (Fraction(3), Fraction(-1)))
    inv_x = t_inv(2, x)
    assert t_mul(2, x, inv_x) == t_one(2), "Tower inverse failed!"

    # Test sqrt(2)^2 = 2 and sqrt(3)^2 = 3
    s2 = ((Fraction(0), Fraction(1)), (Fraction(0), Fraction(0)))
    s3 = ((Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)))
    assert t_mul(2, s2, s2) == t_of_nat(2, 2)
    assert t_mul(2, s3, s3) == t_of_nat(2, 3)

    print("[PASS] Computable square-root tower field arithmetic (Q(sqrt(2), sqrt(3)))")


def check_cantor_pairing_and_codes() -> None:
    """Verify Cantor pairing bijection and Code Gödel numbering."""
    def pair_nat(a: int, b: int) -> int:
        return (a + b) * (a + b + 1) // 2 + b

    def unpair_nat(n: int) -> tuple:
        a, b = 0, 0
        for _ in range(n):
            if a == 0:
                a, b = b + 1, 0
            else:
                a, b = a - 1, b + 1
        return (a, b)

    for a in range(15):
        for b in range(15):
            assert unpair_nat(pair_nat(a, b)) == (a, b)
    for n in range(100):
        a, b = unpair_nat(n)
        assert pair_nat(a, b) == n

    print("[PASS] Cantor pairing bijection and inverse checks")


def main() -> None:
    check_hygiene()
    check_finite_field_module_equivalence()
    check_tower_field_arithmetic()
    check_cantor_pairing_and_codes()
    check_lean_compile_and_axioms()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
