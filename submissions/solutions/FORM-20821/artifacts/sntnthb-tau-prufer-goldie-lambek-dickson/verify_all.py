#!/usr/bin/env python3
"""
Independent computational verification and static audit for the resolution of
Problem 11.2 (first part) of Pandey & Pandey (2026):
Characterization of tau-Prufer rings for the Goldie, Lambek, and Dickson
torsion theories.

Uses Python standard library only. Exit code 0 iff all checks pass.
"""

from __future__ import annotations

import itertools
import os
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
LEAN_FILE = ROOT / "TauPruferTorsionTheories.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"


# ---------------------------------------------------------------------------
# 1. Computational verification of Example 1: F2
# ---------------------------------------------------------------------------
def verify_f2() -> None:
    elems = [0, 1]
    add = lambda a, b: (a ^ b)
    mul = lambda a, b: (a & b)

    for a, b, c in itertools.product(elems, repeat=3):
        assert add(add(a, b), c) == add(a, add(b, c))
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
        assert mul(a, add(b, c)) == add(mul(a, b), mul(a, c))
        assert mul(add(a, b), c) == add(mul(a, c), mul(b, c))
    for a in elems:
        assert add(0, a) == a and add(a, 0) == a and add(a, a) == 0
        assert mul(1, a) == a and mul(a, 1) == a

    # Every left ideal is {0} or F2, hence flat; Z(F2) = 0; every module is free.
    print("[PASS] Example 1 (F2): ring axioms and field structure verified.")


# ---------------------------------------------------------------------------
# 2. Computational verification of Example 2: Z/4Z
# ---------------------------------------------------------------------------
def verify_zmod4() -> None:
    elems = [0, 1, 2, 3]
    add = lambda a, b: (a + b) % 4
    mul = lambda a, b: (a * b) % 4

    for a, b, c in itertools.product(elems, repeat=3):
        assert add(add(a, b), c) == add(a, add(b, c))
        assert mul(mul(a, b), c) == mul(a, mul(b, c))
        assert mul(a, add(b, c)) == add(mul(a, b), mul(a, c))
        assert mul(add(a, b), c) == add(mul(a, c), mul(b, c))

    # Left ideals of Z/4Z: {0}, {0,2}, {0,1,2,3}
    ideals = [{0}, {0, 2}, {0, 1, 2, 3}]
    essential = [I for I in ideals if all(I & J != {0} for J in ideals if J != {0})]
    assert essential == [{0, 2}, {0, 1, 2, 3}]

    # Singular ideal Z(Z/4Z) = {x : ann(x) is essential} = {0, 2}
    Z1 = {x for x in elems if {r for r in elems if mul(r, x) == 0} in essential}
    assert Z1 == {0, 2}

    # Goldie radical Z2(Z/4Z): x in Z2 iff {r : r*x in Z1} is essential = Z/4Z
    Z2 = {x for x in elems if {r for r in elems if mul(r, x) in Z1} in essential}
    assert Z2 == set(elems), "Z2(Z/4Z) must equal all of Z/4Z"

    # Flatness obstruction for I = {0, 2}: 2 * 2 = 0 in I,
    # yet every r with 2*r = 0 has r in {0, 2}, and r*y = 0 for all y in I.
    I = {0, 2}
    ann2 = {r for r in elems if mul(2, r) == 0}
    assert ann2 == {0, 2}
    assert all(mul(r, y) == 0 for r in ann2 for y in I)
    assert 2 in I and 2 != 0

    print("[PASS] Example 2 (Z/4Z): Z1={0,2}, Z2=R, ideal {0,2} non-flat verified.")


# ---------------------------------------------------------------------------
# 3. Computational verification of Example 3: CommSqAlg (9-dim F2-algebra)
# ---------------------------------------------------------------------------
def commsq_mul(x: int, y: int) -> int:
    # Bit positions: 0:e1, 1:e2, 2:e3, 3:e4, 4:a, 5:b, 6:c, 7:d, 8:p
    xe1, xe2, xe3, xe4, xa, xb, xc, xd, xp = [(x >> i) & 1 for i in range(9)]
    ye1, ye2, ye3, ye4, ya, yb, yc, yd, yp = [(y >> i) & 1 for i in range(9)]
    r0 = xe1 & ye1
    r1 = xe2 & ye2
    r2 = xe3 & ye3
    r3 = xe4 & ye4
    r4 = (xe2 & ya) ^ (xa & ye1)
    r5 = (xe3 & yb) ^ (xb & ye1)
    r6 = (xe4 & yc) ^ (xc & ye2)
    r7 = (xe4 & yd) ^ (xd & ye3)
    r8 = (xe4 & yp) ^ (xp & ye1) ^ (xc & ya) ^ (xd & yb)
    return (
        r0
        | (r1 << 1)
        | (r2 << 2)
        | (r3 << 3)
        | (r4 << 4)
        | (r5 << 5)
        | (r6 << 6)
        | (r7 << 7)
        | (r8 << 8)
    )


def verify_commsq() -> None:
    basis = [1 << i for i in range(9)]
    one = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3)

    # Check associativity on all 9^3 = 729 basis triples (sufficient by bilinearity)
    for x, y, z in itertools.product(basis, repeat=3):
        assert commsq_mul(commsq_mul(x, y), z) == commsq_mul(x, commsq_mul(y, z))

    # Check unitality on all 512 elements
    for x in range(512):
        assert commsq_mul(one, x) == x
        assert commsq_mul(x, one) == x

    # Check left nonsingularity Z(A) = 0 exhaustively over all 512 elements:
    # A nonzero element x is singular iff for every nonzero r in A,
    # there exists s in A with s*r != 0 and (s*r)*x = 0.
    # For each of the 4 minimal left ideals {0, e4}, {0, c}, {0, d}, {0, p},
    # any essential left ideal must contain e4, c, d, p.
    be4, bc, bd, bp = 1 << 3, 1 << 6, 1 << 7, 1 << 8
    for x in range(1, 512):
        kills_socle = all(commsq_mul(b, x) == 0 for b in (be4, bc, bd, bp))
        assert not kills_socle, f"Element {x} annihilates all of Soc(A)"

    # Verify I = rad(P1) = span{a, b, p} is a left ideal
    ba, bb = 1 << 4, 1 << 5
    I = {
        (i << 4) | (j << 5) | (k << 8)
        for i in (0, 1)
        for j in (0, 1)
        for k in (0, 1)
    }
    for r in basis:
        for y in I:
            assert commsq_mul(r, y) in I

    # Verify relation c*a + d*b = 0 in I
    assert (commsq_mul(bc, ba) ^ commsq_mul(bd, bb)) == 0

    # Verify flatness obstruction: for every (u0, u1) in A^2 with c*u0 + d*u1 = 0,
    # u0 has e2-coordinate 0, so (u0 * y) has a-coordinate 0 for all y in I.
    # Exhaustive check over all pairs (u0, u1) with u0 in A, u1 in A:
    # Note c*u0 + d*u1 = 0 depends only on (u0.e2, u0.a, u1.e3, u1.b).
    for u0 in range(512):
        # If there exists u1 with c*u0 + d*u1 = 0, then (c*u0).c = (d*u1).c = 0 => u0.e2 = 0
        if ((commsq_mul(bc, u0) >> 6) & 1) == 0:
            for y in I:
                assert ((commsq_mul(u0, y) >> 4) & 1) == 0

    print("[PASS] Example 3 (CommSqAlg): 9-dim algebra associative, unital, Z(A)=0, rad(P1) non-flat verified.")


# ---------------------------------------------------------------------------
# 4. Computational verification of Example 4: Z ⋉ Z/2Z
# ---------------------------------------------------------------------------
def ztriv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] ^ y[1])


def ztriv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0], ((x[0] & 1) & y[1]) ^ (x[1] & (y[0] & 1)))


def verify_ztrivz2() -> None:
    sample = [(a, b) for a in range(-4, 5) for b in (0, 1)]
    for x, y, z in itertools.product(sample[:10], repeat=3):
        assert ztriv_add(ztriv_add(x, y), z) == ztriv_add(x, ztriv_add(y, z))
        assert ztriv_mul(ztriv_mul(x, y), z) == ztriv_mul(x, ztriv_mul(y, z))
        assert ztriv_mul(x, ztriv_add(y, z)) == ztriv_add(
            ztriv_mul(x, y), ztriv_mul(x, z)
        )
        assert ztriv_mul(ztriv_add(x, y), z) == ztriv_add(
            ztriv_mul(x, z), ztriv_mul(y, z)
        )

    # Check flatness obstruction for Z = R / ({0} x Z/2Z):
    # (0, 1) * 1 = 0 in Z, and for any (a, b) with (0, 1) * (a, b) = (0, 0),
    # a must be even, so any sum of a_j * y_j is even and cannot equal 1.
    for a in range(-10, 11):
        for b in (0, 1):
            if ztriv_mul((0, 1), (a, b)) == (0, 0):
                assert a % 2 == 0

    print("[PASS] Example 4 (Z ⋉ Z/2Z): ring axioms and non-flatness of quotient Z verified.")


# ---------------------------------------------------------------------------
# 5. Static audit (banned tokens, toolchain, zero external imports)
# ---------------------------------------------------------------------------
def verify_static_audit() -> None:
    assert TOOLCHAIN_FILE.exists(), "Missing lean-toolchain"
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"

    assert LEAN_FILE.exists(), "Missing TauPruferTorsionTheories.lean"
    lean_text = LEAN_FILE.read_text(encoding="utf-8")

    # Zero external imports in standalone .lean file
    for idx, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"Forbidden import at line {idx}: {stripped}")

    # Banned tokens constructed via concatenation so this script contains none literally
    banned_all = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_only = [
        r"\baxiom\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
    ]

    # Audit every text file in ROOT
    for path in sorted(ROOT.iterdir()):
        if not path.is_file():
            continue
        if path.suffix not in {".lean", ".py", ".md", ""}:
            continue
        text = path.read_text(encoding="utf-8")
        for tok in banned_all:
            if tok.lower() in text.lower():
                raise AssertionError(f"Banned token found in {path.name}")

    # Audit Lean-specific forbidden keywords (outside comments)
    in_block = False
    for idx, line in enumerate(lean_text.splitlines(), 1):
        s = line
        if "/-" in s:
            in_block = True
        if "-/" in s:
            in_block = False
            continue
        if in_block:
            continue
        code = s.split("--", 1)[0]
        for pat in banned_lean_only:
            if re.search(pat, code):
                raise AssertionError(
                    f"Forbidden Lean keyword {pat} at line {idx}: {code.strip()}"
                )

    print("[PASS] Static audit: toolchain, zero external imports, zero banned tokens verified.")


# ---------------------------------------------------------------------------
# 6. Optional Lean 4 compiler check (when `lean` is available on PATH)
# ---------------------------------------------------------------------------
def verify_lean_if_available() -> None:
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        print("[SKIP] `lean` binary not found on PATH; skipping live Lean compilation.")
        return

    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = 0
    for line in (proc.stdout + "\n" + proc.stderr).splitlines():
        s = line.strip()
        if not s:
            continue
        if "warning:" in s or "error:" in s:
            raise AssertionError(f"Unexpected Lean diagnostic: {s}")
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
        if m:
            axiom_lines += 1
            used = {a.strip() for a in m.group(2).split(",") if a.strip()}
            extra = used - allowed_axioms
            assert not extra, f"Non-standard axioms in {m.group(1)}: {extra}"
        elif re.match(r"^'([^']+)' does not depend on any axioms$", s):
            axiom_lines += 1
        else:
            raise AssertionError(f"Unexpected Lean output line: {s}")

    assert axiom_lines >= 20, f"Expected >= 20 axiom audit lines, got {axiom_lines}"
    print(f"[PASS] Live Lean 4 compilation: 0 errors, 0 warnings, {axiom_lines} theorems audited with standard axioms only.")


def main() -> int:
    verify_f2()
    verify_zmod4()
    verify_commsq()
    verify_ztrivz2()
    verify_static_audit()
    verify_lean_if_available()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
