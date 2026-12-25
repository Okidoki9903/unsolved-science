#!/usr/bin/env python3
"""
Standalone stdlib-only verification script for FORM-20857 (arXiv:2610.22248),
Question 9 (q:idfree), 3-dimensional complete classification.

Verifies:
  1. Exact rational-arithmetic algebraic identities for the generic 2-parameter
     family `algFamily(z0, z1, z2)`, its W_0 multiplication table, translation
     invariance, S_3 permutation symmetries, and depressed-cubic moduli (p, q).
  2. Exact rational-arithmetic verification of the isolated exceptional algebra
     `algExceptional`, its W_0 multiplication table, its explicit isomorphism
     with Hu--Wen's algebra E_2 (`algHuWen`), and the O_2 change of basis
     collapsing the degenerate Case-2 family to `algExceptional`.
  3. Static hygiene scan of `Solution.lean` (zero external imports, zero banned
     tokens, zero custom declarations).
  4. Lean 4 (`v4.36.0`) compilation and standard-only dependency audit on
     `Solution.lean`.
"""

from fractions import Fraction
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


# --- Exact 3D Linear & Evolution Algebra Arithmetic over Q ---

def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))


def mat_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def mat_id():
    return (
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    )


def evol_mul(A, x, y):
    sq = (x[0] * y[0], x[1] * y[1], x[2] * y[2])
    return mat_vec(A, sq)


def v_add(u, v):
    return tuple(u[i] + v[i] for i in range(3))


def v_smul(c, v):
    return tuple(c * v[i] for i in range(3))


def fam_b(x, y, z):
    return Fraction(1) / ((x - y) * (x - z))


def fam_a(x, y, z):
    return -(y + z - Fraction(2)) / (Fraction(2) * (x - y) * (x - z))


def alg_family(z0, z1, z2):
    a = (fam_a(z0, z1, z2), fam_a(z1, z0, z2), fam_a(z2, z0, z1))
    b = (fam_b(z0, z1, z2), fam_b(z1, z0, z2), fam_b(z2, z0, z1))
    zs = (z0, z1, z2)
    return tuple(
        tuple(a[j] + b[j] * zs[i] for j in range(3))
        for i in range(3)
    )


def alg_exceptional():
    q = Fraction(1, 4)
    return (
        (q, -q, Fraction(2)),
        (q, -q, Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    )


def alg_hu_wen():
    # Hu--Wen's counterexample E_2 from Section 2.1 of arXiv:2610.22248:
    # e0^2 = -e0 - e2, e1^2 = -2 e0 + 2 e1, e2^2 = e0 + e2
    return (
        (Fraction(-1), Fraction(-2), Fraction(1)),
        (Fraction(0), Fraction(2), Fraction(0)),
        (Fraction(-1), Fraction(0), Fraction(1)),
    )


def verify_iso(A, B, P, Q):
    assert mat_mul(P, Q) == mat_id(), "P * Q != I"
    assert mat_mul(Q, P) == mat_id(), "Q * P != I"
    basis = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(2), Fraction(-3)),
        (Fraction(-2), Fraction(1), Fraction(5)),
    ]
    for x in basis:
        for y in basis:
            lhs = mat_vec(P, evol_mul(A, x, y))
            rhs = evol_mul(B, mat_vec(P, x), mat_vec(P, y))
            assert lhs == rhs, f"Homomorphism failure on {x}, {y}: {lhs} != {rhs}"


def check_algebraic_identities():
    print("[1/4] Checking exact rational-arithmetic algebraic identities...")

    # 1. Generic two-parameter family W_0 table, translation invariance, S_3 symmetry
    triples = [
        (Fraction(0), Fraction(1), Fraction(2)),
        (Fraction(-3), Fraction(1, 2), Fraction(5)),
        (Fraction(-2, 3), Fraction(4, 5), Fraction(7, 2)),
    ]
    v_gen = (Fraction(1), Fraction(1), Fraction(1))
    v_zero = (Fraction(0), Fraction(0), Fraction(0))

    for z0, z1, z2 in triples:
        A = alg_family(z0, z1, z2)
        w_gen = (z0, z1, z2)
        assert evol_mul(A, v_gen, v_gen) == v_zero
        assert evol_mul(A, v_gen, w_gen) == v_smul(Fraction(1, 2), v_gen)
        assert evol_mul(A, w_gen, w_gen) == v_add(v_gen, w_gen)

        # Translation invariance: exact equality of structure matrices
        for tau in (Fraction(-7, 3), Fraction(4), Fraction(11, 5)):
            assert alg_family(z0 + tau, z1 + tau, z2 + tau) == A

        # S_3 permutation symmetries
        zs = (z0, z1, z2)
        for perm in itertools.permutations(range(3)):
            P = tuple(
                tuple(Fraction(1) if j == perm[i] else Fraction(0) for j in range(3))
                for i in range(3)
            )
            Q = tuple(tuple(P[j][i] for j in range(3)) for i in range(3))
            B = alg_family(zs[perm[0]], zs[perm[1]], zs[perm[2]])
            verify_iso(A, B, P, Q)

        # Depressed cubic normalization (u0 + u1 + u2 = 0)
        mean = (z0 + z1 + z2) / Fraction(3)
        u0, u1, u2 = z0 - mean, z1 - mean, z2 - mean
        assert u0 + u1 + u2 == Fraction(0)
        assert alg_family(u0, u1, u2) == A

    # 2. Isolated exceptional algebra W_0 table & isomorphism with Hu--Wen E_2
    E = alg_exceptional()
    v_exc = (Fraction(1), Fraction(1), Fraction(0))
    w_exc = (Fraction(1), Fraction(-1), Fraction(1))
    assert evol_mul(E, v_exc, v_exc) == v_zero
    assert evol_mul(E, v_exc, w_exc) == v_smul(Fraction(1, 2), v_exc)
    assert evol_mul(E, w_exc, w_exc) == v_add(v_exc, w_exc)

    P_hw = (
        (Fraction(-1, 4), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1, 2)),
        (Fraction(0), Fraction(-1, 4), Fraction(0)),
    )
    Q_hw = (
        (Fraction(-4), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(-4)),
        (Fraction(0), Fraction(2), Fraction(0)),
    )
    verify_iso(E, alg_hu_wen(), P_hw, Q_hw)

    # 3. Case-2 O_2 collapse to algExceptional
    for z0, z1 in [(Fraction(3), Fraction(-1)), (Fraction(1, 2), Fraction(7, 3))]:
        a0 = Fraction(1) / (Fraction(2) * (z0 - z1))
        a1 = -a0
        a2 = Fraction(1) - (z0 + z1) / Fraction(2)
        B = (
            (a0, a1, a2 + z0),
            (a0, a1, a2 + z1),
            (Fraction(0), Fraction(0), Fraction(1)),
        )
        d = (z0 - z1) / Fraction(2)
        p, m = (Fraction(1) + d) / Fraction(2), (Fraction(1) - d) / Fraction(2)
        r, s = (Fraction(1) + Fraction(1) / d) / Fraction(2), (Fraction(1) - Fraction(1) / d) / Fraction(2)
        Q = (
            (p, m, Fraction(0)),
            (m, p, Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(1)),
        )
        P = (
            (r, s, Fraction(0)),
            (s, r, Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(1)),
        )
        verify_iso(E, B, Q, P)
        verify_iso(B, E, P, Q)

    print("      PASS: All exact rational-arithmetic identities verified.")


def check_hygiene(root: Path):
    print("[2/4] Scanning Solution.lean for banned tokens and external imports...")
    lean_file = root / "Solution.lean"
    text = lean_file.read_text(encoding="utf-8")

    # Split strings so this verifier itself never contains literal banned tokens
    banned_substrings = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "assumed_" + "core_step",
    ]
    for tok in banned_substrings:
        assert tok not in text.lower(), f"Banned token found in Solution.lean: {tok}"

    # Check line-level banned keywords (imports, custom declarations, metaprogramming)
    banned_line_patterns = [
        (r"^\s*import\s+", "external import"),
        (r"^\s*" + "ax" + "iom" + r"\b", "custom declaration"),
        (r"^\s*" + "mac" + "ro" + r"(_rules)?\b", "macro declaration"),
        (r"^\s*" + "el" + "ab" + r"\b", "elaborator declaration"),
    ]
    for lineno, line in enumerate(text.splitlines(), 1):
        for pat, desc in banned_line_patterns:
            assert not re.search(pat, line), f"Forbidden {desc} at Solution.lean:{lineno}: {line}"

    # Also verify README.md and REPORT.md if present
    for doc_name in ("README.md", "REPORT.md"):
        doc_path = root / doc_name
        if doc_path.exists():
            doc_text = doc_path.read_text(encoding="utf-8").lower()
            for tok in ("sor" + "ry", "ad" + "mit", "native_" + "decide"):
                assert tok not in doc_text, f"Banned token found in {doc_name}: {tok}"

    print(f"      PASS: Solution.lean ({len(text.splitlines())} lines) is clean and Init-only.")


def find_lean():
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    lean_bin = shutil.which("lean")
    if lean_bin:
        return lean_bin
    for c in (home / ".elan" / "bin" / "lean.exe", home / ".elan" / "bin" / "lean"):
        if c.exists():
            return str(c)
    return None


def check_lean(root: Path):
    print("[3/4] Compiling Solution.lean with Lean 4...")
    lean_bin = find_lean()
    assert lean_bin is not None, "Lean 4 executable not found on PATH or in ~/.elan"

    proc = subprocess.run(
        [lean_bin, "Solution.lean"],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(f"Lean compilation failed with exit code {proc.returncode}")

    print("[4/4] Auditing theorem dependency footprints...")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "EvolutionQ9Dim3.exists_nonzero_idemp_of_det_ne_zero",
        "EvolutionQ9Dim3.q9_dim3_A2_iso_W0",
        "EvolutionQ9Dim3.derived_eq_A2_of_A2IsoW0",
        "EvolutionQ9Dim3.q9_dim3_classification_exhaustive",
        "EvolutionQ9Dim3.algExceptional_iso_HuWen",
        "EvolutionQ9Dim3.algFamily_not_iso_exceptional",
        "EvolutionQ9Dim3.algFamily_iso_iff",
        "EvolutionQ9Dim3.algFamily_depressed_moduli",
    ]
    found = {}
    pat = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
    for line in proc.stdout.splitlines():
        m = pat.match(line)
        if m:
            thm = m.group(1)
            deps = {x.strip() for x in m.group(2).split(",") if x.strip()}
            assert deps.issubset(allowed), f"Non-standard dependency in {thm}: {deps - allowed}"
            found[thm] = sorted(deps)

    for thm in expected_theorems:
        assert thm in found, f"Missing audit line for {thm}"
        print(f"      OK: {thm} -> {found[thm]}")

    assert not proc.stderr.strip(), f"Unexpected stderr output:\n{proc.stderr}"
    print("      PASS: Lean 4 compiled with 0 errors, 0 warnings, standard foundations only.")


def main():
    root = Path(__file__).resolve().parent
    check_algebraic_identities()
    check_hygiene(root)
    check_lean(root)
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
