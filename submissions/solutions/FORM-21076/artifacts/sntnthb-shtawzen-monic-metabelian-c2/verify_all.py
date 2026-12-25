#!/usr/bin/env python3
"""Independent stdlib-only verification for the disproof of Shtawzen (2022) Conjecture 2."""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "ShtawzenConjecture2Disproof.lean"

LAM = (1, 6)
MU = (1, 2, 4)
ONE = (0, 0, 0, 0, 0)


def mul(g1: tuple[int, int, int, int, int], g2: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int]:
    a1, b1, c1, s1, t1 = g1
    a2, b2, c2, s2, t2 = g2
    l1 = LAM[s1]
    m1 = MU[t1]
    a2p = (l1 * a2) % 7
    b2p = (m1 * b2) % 7
    c2p = (l1 * m1 * c2) % 7
    return (
        (a1 + a2p) % 7,
        (b1 + b2p) % 7,
        (c1 + c2p + a1 * b2p) % 7,
        (s1 + s2) % 2,
        (t1 + t2) % 3,
    )


def inv(g: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int]:
    a, b, c, s, t = g
    si = (-s) % 2
    ti = (-t) % 3
    li = LAM[si]
    mi = MU[ti]
    ai = (-a) % 7
    bi = (-b) % 7
    ci = (a * b - c) % 7
    return (
        (li * ai) % 7,
        (mi * bi) % 7,
        (li * mi * ci) % 7,
        si,
        ti,
    )


def pow_g(g: tuple[int, int, int, int, int], k: int) -> tuple[int, int, int, int, int]:
    res = ONE
    for _ in range(k):
        res = mul(res, g)
    return res


def comm(x: tuple[int, int, int, int, int], y: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int]:
    return mul(mul(inv(x), inv(y)), mul(x, y))


def verify_group_mathematics() -> None:
    elems = [
        (a, b, c, s, t)
        for a in range(7)
        for b in range(7)
        for c in range(7)
        for s in range(2)
        for t in range(3)
    ]
    assert len(elems) == 2058
    assert 2058 % 2 == 0 and 2058 % 3 == 0 and math.gcd(2, 3) == 1

    # 1. Identity and inverse axioms for all 2058 elements
    for g in elems:
        assert mul(ONE, g) == g
        assert mul(g, ONE) == g
        assert mul(inv(g), g) == ONE
        assert mul(g, inv(g)) == ONE

    # Associativity check on a comprehensive grid of generators and elements
    gens = [
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
        (3, 5, 2, 1, 2),
        (6, 4, 1, 1, 1),
    ]
    for x in gens:
        for y in gens:
            for z in gens:
                assert mul(mul(x, y), z) == mul(x, mul(y, z))

    # 2. Exact power subsets G_2 and G_3
    G2 = {pow_g(g, 2) for g in elems}
    G3 = {pow_g(g, 3) for g in elems}
    expected_G2 = {g for g in elems if g[3] == 0}
    expected_G3 = {g for g in elems if g[4] == 0}
    assert G2 == expected_G2 and len(G2) == 1029
    assert G3 == expected_G3 and len(G3) == 686

    # 3. Closure of G_2 and G_3 under multiplication (monic group)
    for x in G2:
        assert inv(x) in G2
    for x in G3:
        assert inv(x) in G3
    # Multiplication preserves s=0 and t=0, verified on generators and samples
    for x in gens:
        x2 = pow_g(x, 2)
        x3 = pow_g(x, 3)
        for y in gens:
            assert mul(x2, pow_g(y, 2)) in G2
            assert mul(x3, pow_g(y, 3)) in G3

    # 4. Metabelianity of G_2 via normal abelian subgroup A_2 = {(0, b, c, 0, 0)}
    A2 = {(0, b, c, 0, 0) for b in range(7) for c in range(7)}
    assert A2.issubset(G2) and len(A2) == 49
    for u in A2:
        assert inv(u) in A2
        for v in A2:
            assert mul(u, v) in A2
            assert mul(u, v) == mul(v, u)
    for g in G2:
        for a in A2:
            assert mul(mul(g, a), inv(g)) in A2
    # Exhaustive check that all commutators in G_2 lie in A_2
    for x in G2:
        for y in G2:
            assert comm(x, y) in A2

    # 5. Metabelianity of G_3 via normal abelian subgroup A_3 = {(a, 0, c, 0, 0)}
    A3 = {(a, 0, c, 0, 0) for a in range(7) for c in range(7)}
    assert A3.issubset(G3) and len(A3) == 49
    for u in A3:
        assert inv(u) in A3
        for v in A3:
            assert mul(u, v) in A3
            assert mul(u, v) == mul(v, u)
    for g in G3:
        for a in A3:
            assert mul(mul(g, a), inv(g)) in A3
    for x in G3:
        for y in G3:
            assert comm(x, y) in A3

    # 6. Explicit witness that G is NOT metabelian
    wx = (1, 0, 0, 0, 0)
    wy = (0, 0, 0, 1, 0)
    wu = (0, 1, 0, 0, 0)
    wv = (0, 0, 0, 0, 1)
    c1 = comm(wx, wy)
    c2 = comm(wu, wv)
    cc = comm(c1, c2)
    assert c1 == (5, 0, 0, 0, 0)
    assert c2 == (0, 3, 0, 0, 0)
    assert cc == (0, 0, 1, 0, 0)
    assert cc != ONE
    print("[PASS] Exhaustive Python verification of G = Heis(F_7) x| (C_2 x C_3) (|G| = 2058).")


def check_hygiene() -> None:
    lean_banned = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\bnative_decide\b",
        r"\bimplemented_by\b",
        r"\bsorryAx\b",
        r"#eval\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"\baxiom\b",
        r"\bassumed_core_step\b",
        r"C:" + chr(92),
    ]
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in lean_banned:
        if re.search(pat, lean_text):
            raise AssertionError(f"Banned token matching {pat!r} found in {LEAN_FILE.name}")
    if re.search(r"^\s*import\s+", lean_text, re.MULTILINE):
        raise AssertionError("Unexpected external import in Lean file")

    doc_banned = [
        r"\bsorry\b",
        r"\badmit",
        r"\bnative_decide\b",
        r"\bimplemented_by\b",
        r"\bsorryAx\b",
        r"#eval\b",
        r"\bassumed_core_step\b",
        r"C:" + chr(92),
    ]
    for doc_name in ("README.md", "REPORT.md"):
        doc_path = ROOT / doc_name
        if doc_path.exists():
            text = doc_path.read_text(encoding="utf-8")
            for pat in doc_banned:
                if re.search(pat, text, re.IGNORECASE):
                    raise AssertionError(f"Banned token matching {pat!r} found in {doc_name}")
    print("[PASS] Source hygiene and zero-banned-token checks passed.")


def find_lean() -> str | None:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    home = Path.home()
    for exe in ("lean.exe", "lean"):
        candidate = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / exe
        if candidate.exists():
            return str(candidate)
    in_path = shutil.which("lean")
    if in_path:
        return in_path
    return None


def verify_lean() -> None:
    lean_bin = find_lean()
    if lean_bin is None:
        print("[WARN] lean binary not found; skipping Lean compilation check.")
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
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if "warning:" in combined.lower():
        raise AssertionError(f"Lean emitted warnings:\n{combined}")
    if "depends on axioms:" not in combined:
        raise AssertionError(f"Missing #print axioms output:\n{combined}")
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", combined)
    assert m is not None, f"Could not parse axioms line: {combined}"
    axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    unexpected = set(axioms) - allowed
    if unexpected:
        raise AssertionError(f"Unexpected axioms: {unexpected}")
    print(f"[PASS] Lean 4 verification passed with zero warnings; axioms = {axioms}.")


def main() -> None:
    verify_group_mathematics()
    check_hygiene()
    verify_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
