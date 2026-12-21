#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the resolution of the nilpotent/solvable
realization subquestion of Question 36 (q:der) in Kaygorodov-Martin Gonzalez-Viruel
(arXiv:2610.22248).

Verifies:
  1. Exact rational computation of Der(classThreeEvoAlg): dim 8, LCS [8, 4, 2, 0]
     (exact nilpotency class 3), and witness [[B1, B2], B6][6][0] == 1.
  2. Exact rational computation of Der(heisenbergEvoAlg): dim 3, LCS [3, 1, 0]
     (exact nilpotency class 2, isomorphic to the 3D Heisenberg Lie algebra h_3).
  3. Exact rational verification of the 5D filiform Lie algebra f_5: antisymmetry,
     Jacobi identity, LCS [5, 3, 2, 1, 0] (nilpotency class 4, solvable).
  4. Source hygiene checks (zero external imports, zero custom axioms, zero banned tokens).
  5. Live Lean 4 (v4.36.0) compilation and #print axioms audit.
"""

from fractions import Fraction
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "EvolutionDerivationObstruction.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


# ---------------------------------------------------------------------------
# Exact rational linear algebra utilities (pure stdlib)
# ---------------------------------------------------------------------------

def rref(rows):
    """Return (rref_matrix, pivot_cols) over Q."""
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    A = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return A, pivots


def nullspace(rows, ncols):
    """Return a basis of {x in Q^ncols : A x = 0}."""
    A, pivots = rref(rows)
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -A[row_idx][fc]
        basis.append(vec)
    return basis


def row_basis(vecs):
    """Return a linearly independent basis of the span of vecs over Q."""
    if not vecs:
        return []
    A, pivots = rref(vecs)
    return A[:len(pivots)]


def mat_mul(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_bracket(A, B):
    AB = mat_mul(A, B)
    BA = mat_mul(B, A)
    n = len(A)
    return [[AB[i][j] - BA[i][j] for j in range(n)] for i in range(n)]


def flatten(M):
    return [x for row in M for x in row]


def unflatten(v, n):
    return [v[i * n : (i + 1) * n] for i in range(n)]


def compute_der_basis(M):
    """
    Compute an exact Q-basis of Der(A) for the evolution algebra with structure
    matrix M (e_i * e_i = sum_k M[i][k] e_k, e_i * e_j = 0 for i != j).
    Column j of D is D(e_j), i.e., D(e_j) = sum_i D[i][j] e_i.
    """
    n = len(M)
    eqs = []
    # 1. For i < j and each k: D[j][i] * M[j][k] + D[i][j] * M[i][k] = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(n):
                row = [Fraction(0)] * (n * n)
                row[j * n + i] += M[j][k]
                row[i * n + j] += M[i][k]
                if any(x != 0 for x in row):
                    eqs.append(row)
    # 2. For each i and k: sum_m D[k][m] * M[i][m] - 2 * D[i][i] * M[i][k] = 0
    for i in range(n):
        for k in range(n):
            row = [Fraction(0)] * (n * n)
            for m in range(n):
                row[k * n + m] += M[i][m]
            row[i * n + i] -= Fraction(2) * M[i][k]
            if any(x != 0 for x in row):
                eqs.append(row)
    ns = nullspace(eqs, n * n)
    return [unflatten(v, n) for v in ns]


def lower_central_series_dims(basis_mats):
    """Compute [dim L^1, dim L^2, ...] until stabilization (0 for nilpotent)."""
    n = len(basis_mats[0]) if basis_mats else 0
    L_vecs = row_basis([flatten(M) for M in basis_mats])
    L_mats = [unflatten(v, n) for v in L_vecs]
    cur_mats = list(L_mats)
    dims = [len(cur_mats)]
    for _ in range(20):
        if not cur_mats:
            break
        prods = [flatten(mat_bracket(A, B)) for A in L_mats for B in cur_mats]
        nxt_vecs = row_basis(prods)
        dims.append(len(nxt_vecs))
        if len(nxt_vecs) == len(cur_mats):
            break
        cur_mats = [unflatten(v, n) for v in nxt_vecs]
    return dims


def is_derivation(M, D):
    n = len(M)
    for i in range(n):
        for j in range(n):
            if i != j:
                for k in range(n):
                    if D[j][i] * M[j][k] + D[i][j] * M[i][k] != 0:
                        return False
    for i in range(n):
        for k in range(n):
            lhs = sum(D[k][m] * M[i][m] for m in range(n))
            rhs = Fraction(2) * D[i][i] * M[i][k]
            if lhs != rhs:
                return False
    return True


# ---------------------------------------------------------------------------
# 1. Sharpness witness: 8D Q-rational evolution algebra of exact class 3
# ---------------------------------------------------------------------------

def verify_class_three_witness():
    lam = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(1)]
    M = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(5):
        for j in (0, 1, 5):
            M[i][j] = lam[i]
    for j in (2, 3, 5, 6):
        M[5][j] = Fraction(1)
    for j in (2, 3, 5):
        M[7][j] = Fraction(1)
    M[7][6] = Fraction(2)

    der_basis = compute_der_basis(M)
    lcs = lower_central_series_dims(der_basis)
    assert len(der_basis) == 8, f"Expected dim Der(A_3) = 8, got {len(der_basis)}"
    assert lcs == [8, 4, 2, 0], f"Expected LCS [8, 4, 2, 0], got {lcs}"

    # Verify explicit witness derivations B1, B2, B6 from Section 8 of Lean file
    B1 = [[Fraction(0)] * 8 for _ in range(8)]
    B1[0][4] = Fraction(1)
    B1[1][4] = Fraction(1)
    B1[4][0] = Fraction(-1)
    B1[4][1] = Fraction(1)

    B2 = [[Fraction(0)] * 8 for _ in range(8)]
    B2[2][4] = Fraction(1)
    B2[3][4] = Fraction(1)
    B2[4][2] = Fraction(-1)
    B2[4][3] = Fraction(1)

    B6 = [[Fraction(0)] * 8 for _ in range(8)]
    B6[6][0] = Fraction(-1)
    B6[6][2] = Fraction(-1)
    B6[6][5] = Fraction(1)

    assert is_derivation(M, B1), "B1 is not a derivation!"
    assert is_derivation(M, B2), "B2 is not a derivation!"
    assert is_derivation(M, B6), "B6 is not a derivation!"

    W = mat_bracket(mat_bracket(B1, B2), B6)
    assert W[6][0] == Fraction(1), f"Expected [[B1, B2], B6][6][0] == 1, got {W[6][0]}"
    print("[PASS] 8D sharpness witness classThreeEvoAlg: dim Der = 8, LCS = [8, 4, 2, 0] (exact class 3), [[B1, B2], B6][6][0] = 1")


# ---------------------------------------------------------------------------
# 2. Heisenberg witness: 6D Q-rational evolution algebra with Der(A) = h_3
# ---------------------------------------------------------------------------

def verify_heisenberg_witness():
    # e_i^2 = lam_i * (e0 + e1 + e5) for i in 0..4, lam = (1, -1, 1, -1, 1)
    # e5^2 = e2 + e3 + e5
    lam = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(1)]
    M = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(5):
        for j in (0, 1, 5):
            M[i][j] = lam[i]
    for j in (2, 3, 5):
        M[5][j] = Fraction(1)

    der_basis = compute_der_basis(M)
    lcs = lower_central_series_dims(der_basis)
    assert len(der_basis) == 3, f"Expected dim Der(A_h3) = 3, got {len(der_basis)}"
    assert lcs == [3, 1, 0], f"Expected LCS [3, 1, 0] (Heisenberg h_3), got {lcs}"
    print("[PASS] 6D Heisenberg witness: dim Der = 3, LCS = [3, 1, 0] (exact class 2, h_3)")


# ---------------------------------------------------------------------------
# 3. 5D filiform Lie algebra f_5 (class 4, solvable)
# ---------------------------------------------------------------------------

def verify_filiform5():
    def br(u, v):
        return [
            Fraction(0),
            Fraction(0),
            u[0] * v[1] - v[0] * u[1],
            u[0] * v[2] - v[0] * u[2],
            u[0] * v[3] - v[0] * u[3],
        ]

    basis = [[Fraction(1 if i == j else 0) for j in range(5)] for i in range(5)]
    # Antisymmetry & Jacobi on basis
    for x in basis:
        assert br(x, x) == [Fraction(0)] * 5
        for y in basis:
            bxy = br(x, y)
            byx = br(y, x)
            assert [bxy[k] + byx[k] for k in range(5)] == [Fraction(0)] * 5
            for z in basis:
                t1 = br(x, br(y, z))
                t2 = br(y, br(z, x))
                t3 = br(z, br(x, y))
                assert [t1[k] + t2[k] + t3[k] for k in range(5)] == [Fraction(0)] * 5

    # Lower central series
    cur = list(basis)
    dims = [len(cur)]
    for _ in range(10):
        if not cur:
            break
        nxt = row_basis([br(x, y) for x in basis for y in cur])
        dims.append(len(nxt))
        cur = nxt
    assert dims == [5, 3, 2, 1, 0], f"Expected f_5 LCS [5, 3, 2, 1, 0], got {dims}"

    e0, e1 = basis[0], basis[1]
    c3 = br(br(br(e0, e1), e0), e0)
    assert c3 == [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    print("[PASS] 5D filiform Lie algebra f_5: Jacobi verified, LCS = [5, 3, 2, 1, 0] (exact class 4)")


# ---------------------------------------------------------------------------
# 4. Hygiene audit (zero banned tokens, zero external imports, zero custom axioms)
# ---------------------------------------------------------------------------

def verify_hygiene():
    banned_tokens = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lean_forbidden_decls = [
        r"^\s*import\b",
        r"^\s*axiom\b",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]

    files_to_scan = [
        LEAN_FILE,
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "verify_all.py",
    ]
    for path in files_to_scan:
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_tokens:
            assert tok.lower() not in low, f"Banned token {tok!r} found in {path.name}"

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for pat in lean_forbidden_decls:
        m = re.search(pat, lean_text, flags=re.MULTILINE)
        assert m is None, f"Forbidden Lean declaration matching {pat!r} found: {m.group(0)!r}"

    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"
    print("[PASS] Hygiene audit: zero banned tokens, zero external imports, zero custom axioms, toolchain v4.36.0")


# ---------------------------------------------------------------------------
# 5. Live Lean 4 compilation and #print axioms verification
# ---------------------------------------------------------------------------

def find_lean_binary():
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    which = shutil.which("lean")
    if which:
        return which
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.is_file():
            return str(cand)
    raise FileNotFoundError("Could not locate Lean 4 binary (set LEAN_BIN or add lean to PATH).")


def verify_lean():
    lean_bin = find_lean_binary()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE.name)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"Lean 4 compilation failed (exit {proc.returncode}):\n{out}"
    assert "warning:" not in out.lower(), f"Lean 4 emitted warnings:\n{out}"
    assert "error:" not in out.lower(), f"Lean 4 emitted errors:\n{out}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "EvolutionDerivationObstruction.der_nilpotent_class_le_three",
        "EvolutionDerivationObstruction.filiform5_not_realizable",
        "EvolutionDerivationObstruction.classThreeEvoAlg_exact_class_three",
    ]
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE)
    found = {}
    for m in pattern.finditer(out):
        thm = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[thm] = axioms

    for thm in expected_theorems:
        assert thm in found, f"Missing #print axioms output for {thm}!\nOutput:\n{out}"
        extra = found[thm] - allowed
        assert not extra, f"Unexpected axioms for {thm}: {extra}"

    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(f"[PASS] Live Lean 4 compilation: 0 errors, 0 warnings, {line_count} lines")
    for thm in expected_theorems:
        print(f"       {thm}: axioms = {sorted(found[thm])}")


def main():
    verify_class_three_witness()
    verify_heisenberg_witness()
    verify_filiform5()
    verify_hygiene()
    verify_lean()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
