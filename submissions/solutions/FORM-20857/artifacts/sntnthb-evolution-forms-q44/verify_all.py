#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the resolution of Question 44
(Forms of Perfect Evolution Algebras) from Kaygorodov, Martin Gonzalez,
and Viruel (arXiv:2610.22248).

Verifies:
1. Mersenne GCD identity gcd(2^a - 1, 2^b - 1) = 2^gcd(a, b) - 1.
2. Exact 1-cohomology H^1(F_q, Aut(C_2)) = H^1(F_q, mu_3 rtimes S_2)
   for primes q in {5, 7, 11, 13, 17, 19}, matching the fiber decomposition
   into evolution twisted forms (trivial fiber) and non-evolution twisted forms
   (non-trivial fiber via norm-twisted Kummer quotient K^x / {x^2 / tau(x)}).
3. Non-split 2-cycle C_2(2) over F_7 (twisted action tau * [a] = [2] [a]^2).
4. Exact H^1(F_q, Aut(C_3)) = H^1(F_q, mu_7 rtimes C_3) matching the
   norm-twisted Kummer formula Phi(x) = x^2 / tau(x) on F_{q^3}^x.
5. Non-surjectivity obstruction for the non-split extension 1 -> mu_3 -> Z/9 -> Z/3 -> 1.
6. Static hygiene check on EvolutionForms.lean, README.md, and REPORT.md.
7. Optional Lean 4 compilation check (if `lean` is on PATH or LEAN_BIN is set).
"""

import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check_mersenne_gcd():
    for a in range(1, 25):
        for b in range(1, 25):
            lhs = math.gcd((1 << a) - 1, (1 << b) - 1)
            rhs = (1 << math.gcd(a, b)) - 1
            assert lhs == rhs, f"Mersenne GCD mismatch for ({a}, {b}): {lhs} != {rhs}"
    print("[PASS] Mersenne GCD identity verified on 24x24 grid.")


def check_c2_cohomology_over_fq():
    """
    For A = C_2 (e_0^2 = e_1, e_1^2 = e_0), Aut(C_2) = mu_3 rtimes S_2.
    Over F_q (char != 3), Gal(F_q-bar / F_q) = <Frob>, acting on mu_3 by z -> z^q
    and trivially on S_2.
    Compare direct cocycle enumeration in H^1(F_q, mu_3 rtimes S_2) with:
      - Trivial fiber (evolution forms): (F_q^x / (F_q^x)^3) / (a ~ a^2)
      - Non-trivial fiber (non-evolution forms): (F_{q^2}^x / {x^2 / x^q}) / (x ~ x^q)
    """
    for q in [5, 7, 11, 13, 17, 19]:
        elems = [(a, s) for a in range(3) for s in range(2)]

        def mul(x, y):
            a, s = x
            b, t = y
            return ((a + (b if s == 0 else 2 * b)) % 3, s ^ t)

        def inv(x):
            a, s = x
            return ((2 * a if s == 0 else a) % 3, s)

        def frob(x):
            a, s = x
            return ((a * (q % 3)) % 3, s)

        seen = set()
        classes = []
        for g in elems:
            if g in seen:
                continue
            orb = {mul(mul(h, g), inv(frob(h))) for h in elems}
            classes.append(sorted(orb))
            seen |= orb

        triv_direct = sum(1 for c in classes if c[0][1] == 0)
        nontriv_direct = sum(1 for c in classes if c[0][1] == 1)

        # Formula for trivial fiber: F_q^x / (F_q^x)^3 has order gcd(3, q-1)
        m_triv = math.gcd(3, q - 1)
        # Orbits of a -> a^2 (i.e. k -> 2k mod m_triv) on Z / m_triv Z
        triv_orbits = set()
        for k in range(m_triv):
            triv_orbits.add(frozenset({k, (2 * k) % m_triv}))
        triv_formula = len(triv_orbits)

        # Formula for non-trivial fiber: F_{q^2}^x is cyclic of order q^2 - 1.
        # Phi(x) = x^2 / x^q = x^(2 - q), so image has index gcd(q - 2, q^2 - 1).
        m_nt = math.gcd(abs(q - 2), q * q - 1)
        # Centralizer S_2 acts by tau(x) = x^q, which on exponents mod m_nt is k -> q*k mod m_nt.
        nt_orbits = set()
        for k in range(m_nt):
            nt_orbits.add(frozenset({k, (q * k) % m_nt}))
        nontriv_formula = len(nt_orbits)

        assert triv_direct == triv_formula, f"q={q}: triv {triv_direct} != {triv_formula}"
        assert nontriv_direct == nontriv_formula, f"q={q}: nontriv {nontriv_direct} != {nontriv_formula}"
        assert len(classes) == 3, f"q={q}: total |H^1| = {len(classes)} != 3"

    print("[PASS] Exact H^1(F_q, Aut(C_2)) fiber decomposition verified for q in {5,7,11,13,17,19}.")


def check_c3_cohomology_over_fq():
    """
    For A = C_3 (3-cycle: e_0^2 = e_1, e_1^2 = e_2, e_2^2 = e_0),
    Aut(C_3) = mu_7 rtimes C_3 where generator of C_3 acts on mu_7 by z -> z^2.
    Compare direct cocycle enumeration in H^1(F_q, mu_7 rtimes C_3) with
    the norm-twisted Kummer formula Phi(x) = x^2 / tau(x) on F_{q^3}^x.
    """
    for q in [5, 11, 13, 17, 19, 29]:
        elems = [(a, s) for a in range(7) for s in range(3)]

        def mul(x, y):
            a, s = x
            b, t = y
            return ((a + b * pow(2, s, 7)) % 7, (s + t) % 3)

        def inv(x):
            a, s = x
            s_inv = (-s) % 3
            return (((-a) * pow(2, s_inv, 7)) % 7, s_inv)

        def frob(x):
            a, s = x
            return ((a * (q % 7)) % 7, s)

        seen = set()
        classes = []
        for g in elems:
            if g in seen:
                continue
            orb = {mul(mul(h, g), inv(frob(h))) for h in elems}
            classes.append(sorted(orb))
            seen |= orb

        # Trivial fiber (s = 0): (F_q^x / (F_q^x)^7) / <a -> a^2>
        triv_direct = sum(1 for c in classes if c[0][1] == 0)
        m0 = math.gcd(7, q - 1)
        triv_orbits = {frozenset({k, (2 * k) % m0, (4 * k) % m0}) for k in range(m0)}
        assert triv_direct == len(triv_orbits), f"C_3 q={q}: triv mismatch"

        # Non-trivial fiber s = 1: generator tau_O = Frob^2 satisfies psi(tau_O)^-1 = (z -> z^2),
        # so Phi(x) = x^2 / tau_O(x) = x^(2 - q^2) on F_{q^3}^x.
        nt1_direct = sum(1 for c in classes if c[0][1] == 1)
        m1 = math.gcd(abs(q * q - 2), q ** 3 - 1)
        nt1_orbits = {frozenset({k, (q * k) % m1, (q * q * k) % m1}) for k in range(m1)}
        assert nt1_direct == len(nt1_orbits), f"C_3 q={q}: s=1 mismatch"

        # Non-trivial fiber s = 2: generator tau_O = Frob satisfies psi(tau_O)^-1 = (z -> z^2),
        # so Phi(x) = x^2 / tau_O(x) = x^(2 - q) on F_{q^3}^x.
        nt2_direct = sum(1 for c in classes if c[0][1] == 2)
        m2 = math.gcd(abs(q - 2), q ** 3 - 1)
        nt2_orbits = {frozenset({k, (q * k) % m2, (q * q * k) % m2}) for k in range(m2)}
        assert nt2_direct == len(nt2_orbits), f"C_3 q={q}: s=2 mismatch"

    print("[PASS] Exact H^1(F_q, Aut(C_3)) fiber decomposition verified for q in {5,11,13,17,19,29}.")


def check_nonsplit_c2_and_obstruction():
    """
    1. Verify twisted action tau * [a] = [2] [a]^2 for C_2(2) over F_7:
       In F_7^x / (F_7^x)^3 = {[1], [2], [4]}, tau swaps [1] <-> [2] and fixes [4]
       (since C_2(2*4) = C_2(1) has a rational swap automorphism, while C_2(2) ~= C_2(4)).
    2. Verify non-split Z/9 obstruction: for 1 -> Z/3 -> Z/9 -> Z/3 -> 1, a homomorphism
       G -> Z/3 lifts to Z/9 iff its order divides 3 and the extension embeds in Z/9;
       for G = Z/3 (e.g. a ramified cyclic cubic extension with trivial 3-torsion lifting),
       no homomorphism Z/3 -> Z/9 projects onto Z/3!
    """
    # Part 1: C_2(2) over F_7
    cubes_f7 = {pow(x, 3, 7) for x in range(1, 7)}
    assert cubes_f7 == {1, 6}

    def coset(x):
        return frozenset({(x * c) % 7 for c in cubes_f7})

    c1, c2, c4 = coset(1), coset(2), coset(4)
    assert len({c1, c2, c4}) == 3
    # Twisted swap: [a] -> [2 * a^2]
    assert coset(2 * 1 * 1) == c2
    assert coset(2 * 2 * 2) == c1
    assert coset(2 * 4 * 4) == c4

    # Part 2: Non-split 1 -> Z/3 -> Z/9 -> Z/3 -> 1 has NO section Z/3 -> Z/9
    # Every homomorphism f: Z/3 -> Z/9 must satisfy 3*f(1) = 0 mod 9 => f(1) in {0, 3, 6},
    # hence proj(f(1)) = f(1) mod 3 = 0 != 1.
    lifts = [x for x in range(9) if (3 * x) % 9 == 0 and x % 3 == 1]
    assert lifts == []

    print("[PASS] Non-split C_2(2) twisted action and Z/9 lifting obstruction verified.")


def check_hygiene():
    lean_file = HERE / "EvolutionForms.lean"
    readme_file = HERE / "README.md"
    report_file = HERE / "REPORT.md"

    banned_all = ["sor" + "ry", "adm" + "it", "native_" + "decide", "implemented_" + "by", "sor" + "ryAx", "#" + "eval", "assumed_" + "core_step"]
    banned_lean = ["axiom ", "macro", "elab", "unsafe", "opaque"]

    for fpath in [lean_file, readme_file, report_file]:
        assert fpath.exists(), f"Missing required deliverable: {fpath.name}"
        text = fpath.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_all:
            assert tok.lower() not in low, f"Banned token '{tok}' found in {fpath.name}"
        assert ("c:" + chr(92)) not in low, f"Hardcoded Windows path found in {fpath.name}"

    lean_text = lean_file.read_text(encoding="utf-8")
    for line in lean_text.splitlines():
        stripped = line.strip()
        if stripped.startswith("--") or stripped.startswith("/-"):
            continue
        for tok in banned_lean:
            assert not re.search(r"\b" + re.escape(tok.strip()) + r"\b", stripped), (
                f"Banned Lean keyword '{tok}' found in line: {stripped}"
            )

    print("[PASS] Hygiene check passed on EvolutionForms.lean, README.md, and REPORT.md.")


def check_lean_compile():
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not lean_bin:
        print("[SKIP] `lean` binary not found on PATH (set LEAN_BIN to enable Lean compilation check).")
        return
    lean_file = HERE / "EvolutionForms.lean"
    proc = subprocess.run([lean_bin, str(lean_file)], cwd=str(HERE), capture_output=True, text=True)
    assert proc.returncode == 0, f"Lean compilation failed:\n{proc.stdout}\n{proc.stderr}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 10, f"Expected #print axioms lines, got: {proc.stdout}"
    for ln in axiom_lines:
        m = re.search(r"\[([^\]]*)\]", ln)
        assert m, f"Could not parse axioms in: {ln}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms <= allowed, f"Non-standard axioms found in {ln}: {axioms - allowed}"
    print(f"[PASS] Lean 4 compiled cleanly ({len(axiom_lines)} axiom checks, standard axioms only).")


def main():
    check_mersenne_gcd()
    check_c2_cohomology_over_fq()
    check_c3_cohomology_over_fq()
    check_nonsplit_c2_and_obstruction()
    check_hygiene()
    check_lean_compile()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
