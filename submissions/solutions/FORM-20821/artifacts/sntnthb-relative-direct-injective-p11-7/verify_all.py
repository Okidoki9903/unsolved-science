#!/usr/bin/env python3
"""
Portable independent verification suite for the resolution of the C2/D2
reduction question in Problem 11.7 of Pandey & Pandey (2026)
(RelativeDirectInjective.lean).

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
LEAN_FILE = ROOT / "RelativeDirectInjective.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"
README_FILE = ROOT / "README.md"
REPORT_FILE = ROOT / "REPORT.md"

EXPECTED_THEOREMS = [
    "RelativeDirectInjective.pDirectInjective_eq_C2_imp_pInjective_eq_injective",
    "RelativeDirectInjective.c2_reduction_iff_all",
    "RelativeDirectInjective.pDirectProjective_eq_D2_imp_pProjective_eq_projective",
    "RelativeDirectInjective.d2_reduction_iff_all",
    "RelativeDirectInjective.both_reduction_iff_all",
    "RelativeDirectInjective.projGen_hasEnoughPProjectives",
    "RelativeDirectInjective.injCogen_hasEnoughPInjectives",
    "RelativeDirectInjective.P_Q_ne_all",
    "RelativeDirectInjective.P_Q_d2_fails",
    "RelativeDirectInjective.P_Q_c2_holds",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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

    for line in lean_text.splitlines():
        if line.strip().startswith("import "):
            raise AssertionError(f"External import not allowed in standalone Lean file: {line}")

    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"

    for md in (README_FILE, REPORT_FILE):
        md_text = md.read_text(encoding="utf-8")
        if re.search(r"(?<!\*)\*[^*\n]*\$[^*\n]*\*(?!\*)", md_text):
            raise AssertionError(f"Found italic-wrapped math in {md.name}")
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
        if "warning:" in line.lower() or "error:" in line.lower():
            raise AssertionError(f"Unexpected Lean diagnostic: {line}")

    # Parse multi-line #print axioms blocks
    pattern = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
    found = {}
    for m in pattern.finditer(combined):
        name = m.group(1).strip()
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[name] = axioms

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise AssertionError(f"Missing #print axioms output for {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Non-standard axioms for {thm}: {extra}")

    print(f"[PASS] Live Lean 4 compilation (0 errors, 0 warnings, {len(EXPECTED_THEOREMS)} theorems audited)")


def check_z2_valuation_and_bounded_c2() -> None:
    """Independent algebraic tests on Z_{(2)} valuation factoring and finite 2-group C2 behavior."""
    # 1. Test 2-adic factorization r = 2^k * u in Z_{(2)} for nonzero r = num / den (den odd).
    for num in range(-40, 41):
        if num == 0:
            continue
        for den in (1, 3, 5, 7, 9):
            r = Fraction(num, den)
            k = 0
            m = abs(num)
            while m % 2 == 0:
                m //= 2
                k += 1
            sign = 1 if num > 0 else -1
            u = Fraction(sign * m, den)
            v = Fraction(sign * den, m)
            assert r == (2 ** k) * u
            assert u * v == 1
            assert u.denominator % 2 == 1 and v.denominator % 2 == 1

    # 2. Check C2 on finite abelian 2-groups Z/2^a x Z/2^b:
    # A finite 2-group is homogeneous (a == b) iff it is C2!
    def subgroups_of_mod(a: int, b: int):
        """Enumerate all subgroups of Z/2^a x Z/2^b (small a, b)."""
        na, nb = 1 << a, 1 << b
        elems = [(x, y) for x in range(na) for y in range(nb)]

        def closure(gens):
            s = {(0, 0)}
            changed = True
            while changed:
                changed = False
                new_items = set()
                for x1, y1 in s:
                    for gx, gy in gens:
                        p = ((x1 + gx) % na, (y1 + gy) % nb)
                        if p not in s:
                            new_items.add(p)
                if new_items:
                    s |= new_items
                    changed = True
            return frozenset(s)

        subs = {frozenset({(0, 0)})}
        for e1 in elems:
            subs.add(closure([e1]))
            for e2 in elems:
                subs.add(closure([e1, e2]))
        return subs

    def is_direct_summand(sub, all_subs, total_size):
        for comp in all_subs:
            if len(sub) * len(comp) == total_size and len(sub & comp) == 1:
                return True
        return False

    def order_profile(sub, na, nb):
        """Isomorphism invariant for finite abelian 2-groups: sorted element orders."""
        orders = []
        for x, y in sub:
            ord_e = 1
            cx, cy = x, y
            while (cx, cy) != (0, 0):
                cx = (cx + x) % na
                cy = (cy + y) % nb
                ord_e += 1
            orders.append(ord_e)
        return tuple(sorted(orders))

    for a, b, expected_c2 in [(1, 1, True), (2, 2, True), (1, 2, False), (1, 3, False), (2, 3, False)]:
        na, nb = 1 << a, 1 << b
        subs = subgroups_of_mod(a, b)
        summands = [s for s in subs if is_direct_summand(s, subs, na * nb)]
        summand_profiles = {order_profile(s, na, nb) for s in summands}
        is_c2 = all(
            is_direct_summand(s, subs, na * nb)
            for s in subs
            if order_profile(s, na, nb) in summand_profiles
        )
        assert is_c2 == expected_c2, f"Mismatch for Z/2^{a} x Z/2^{b}: got {is_c2}, expected {expected_c2}"

    print("[PASS] Independent Python algebraic checks (Z_{(2)} factoring & finite 2-group C2 classification)")


def main() -> int:
    check_hygiene()
    check_lean_compile_and_axioms()
    check_z2_valuation_and_bounded_c2()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
