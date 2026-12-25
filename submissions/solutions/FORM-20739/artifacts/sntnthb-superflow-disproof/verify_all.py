#!/usr/bin/env python3
"""
Independent verification suite for the disproof of Problem 11 (Section 8)
of G. Alkauskas, arXiv:1609.09842:
  "Is it true that for n >= 3, one has psi_n = 2?"

Checks:
  1. Hygiene check on SuperflowDisproof.lean (zero imports, zero banned tokens).
  2. Lean 4 compilation of SuperflowDisproof.lean (exit code 0, 0 warnings/errors).
  3. Axiom audit (#print axioms) on all exported theorems (only standard Lean axioms).
  4. Independent exact rational arithmetic verification of:
     - G2 = C3^2 \rtimes C4 <= GL(4, Z) (order 36, absolutely irreducible, psi_4 <= 3/2 < 2).
     - H_n = D3 x C2 <= GL(n, Z) for n = 3, 4, 5, 6 (order 12, psi_n <= 12/n! < 2 for n >= 4).
     - S5 on V_{(3,2)} <= GL(5, Z) (order 120, primitive & absolutely irreducible, psi_5 <= 1 < 2).
"""

from fractions import Fraction
import itertools
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "SuperflowDisproof.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPORTED_THEOREMS = [
    "SuperflowDisproof.allG2_length",
    "SuperflowDisproof.allG2_nodup",
    "SuperflowDisproof.g2ToMat_mul",
    "SuperflowDisproof.g2ToMat_one",
    "SuperflowDisproof.g2ToMat_inv_left",
    "SuperflowDisproof.g2ToMat_inv_right",
    "SuperflowDisproof.g2ToMat_injective",
    "SuperflowDisproof.g2_preserves_gramB4",
    "SuperflowDisproof.g2_character_norm",
    "SuperflowDisproof.g2_absolutely_irreducible",
    "SuperflowDisproof.theorem1_irreducible_n4_superflow",
    "SuperflowDisproof.theorem1_order_strictly_less_than_two_fact4",
    "SuperflowDisproof.allH12_length",
    "SuperflowDisproof.allH12_nodup",
    "SuperflowDisproof.h12Act_faithful",
    "SuperflowDisproof.theorem2_all_n_superflow",
    "SuperflowDisproof.theorem2_order_strictly_less_than_two_fact",
]


def find_lean_exe() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    user_home = Path.home()
    candidate = user_home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if candidate.is_file():
        return str(candidate)
    candidate_unix = user_home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if candidate_unix.is_file():
        return str(candidate_unix)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4 executable (lean / lean.exe).")


def check_hygiene() -> None:
    print("[1/4] Checking hygiene of SuperflowDisproof.lean...")
    text = LEAN_FILE.read_text(encoding="utf-8")
    # Zero external imports
    for idx, line in enumerate(text.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import at line {idx}: {line}")
    # Zero banned tokens anywhere in the file (constructed dynamically)
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "unsafe" + "Cast",
        "#ev" + "al",
        "ax" + "iom ",
        "implemented_" + "by",
        "extern ",
    ]
    for tok in banned:
        if tok in text:
            raise AssertionError(f"Banned token found in Lean file: {tok!r}")
    print(f"  PASS: {len(text.splitlines())} lines, zero imports, zero banned tokens.")


def check_lean_compile_and_axioms() -> None:
    lean_exe = find_lean_exe()
    print(f"[2/4] Compiling SuperflowDisproof.lean with {lean_exe}...")
    with tempfile.TemporaryDirectory() as tmpdir:
        olean_path = Path(tmpdir) / "SuperflowDisproof.olean"
        res = subprocess.run(
            [lean_exe, "-o", str(olean_path), str(LEAN_FILE)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise AssertionError(f"Lean compilation failed (rc={res.returncode}):\n{res.stdout}\n{res.stderr}")
        if res.stdout.strip() or res.stderr.strip():
            raise AssertionError(f"Unexpected compiler output/warnings:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
        print("  PASS: Compiled with exit code 0 and 0 warnings.")

        print("[3/4] Auditing #print axioms on all exported theorems...")
        audit_lines = ["import SuperflowDisproof"] + [f"#print axioms {thm}" for thm in EXPORTED_THEOREMS]
        tmp_file = Path(tmpdir) / "AxiomAudit.lean"
        tmp_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = tmpdir + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        res2 = subprocess.run([lean_exe, str(tmp_file)], capture_output=True, text=True, env=env)
        if res2.returncode != 0:
            raise AssertionError(f"Axiom audit failed:\n{res2.stdout}\n{res2.stderr}")
        out = res2.stdout
        for thm in EXPORTED_THEOREMS:
            m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
            m_some = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
            if m_none:
                axioms = set()
            elif m_some:
                axioms = {a.strip() for a in m_some.group(1).split(",") if a.strip()}
            else:
                raise AssertionError(f"Could not parse axioms for {thm} in:\n{out}")
            bad = axioms - ALLOWED_AXIOMS
            if bad:
                raise AssertionError(f"Disallowed axioms for {thm}: {bad}")
    print(f"  PASS: All {len(EXPORTED_THEOREMS)} exported theorems use only standard axioms <= {sorted(ALLOWED_AXIOMS)}.")


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def transpose(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def generate_group(gens, n):
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    group = {tuple(tuple(r) for r in I): I}
    queue = [I]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = mat_mul(cur, g)
            t = tuple(tuple(r) for r in nxt)
            if t not in group:
                group[t] = nxt
                queue.append(nxt)
    return list(group.values())


def rref_nullity(rows, ncols):
    A = [row[:] for row in rows]
    pivots = 0
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(A)):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(ncols)]
        pivots += 1
        r += 1
    return ncols - pivots


def quad_equivariant_dim(gens, n):
    monoms = [(i, j) for i in range(n) for j in range(i, n)]
    mon_idx = {m: k for k, m in enumerate(monoms)}
    M_count = len(monoms)
    ncols = n * M_count
    rows = []
    for M in gens:
        S2 = [[Fraction(0)] * M_count for _ in range(M_count)]
        for m_ab, (a, b) in enumerate(monoms):
            for i in range(n):
                for j in range(n):
                    val = Fraction(M[a][i] * M[b][j])
                    if val != 0:
                        k = mon_idx[(min(i, j), max(i, j))]
                        S2[m_ab][k] += val
        for r in range(n):
            for k in range(M_count):
                row = [Fraction(0)] * ncols
                for m in range(M_count):
                    row[r * M_count + m] += S2[m][k]
                for s_idx in range(n):
                    row[s_idx * M_count + k] -= Fraction(M[r][s_idx])
                if any(x != 0 for x in row):
                    rows.append(row)
    return rref_nullity(rows, ncols)


def check_computational() -> None:
    print("[4/4] Running independent exact rational arithmetic checks...")

    # 4a. G2 = C3^2 \rtimes C4 in GL(4, Z), order 36, absolutely irreducible
    g1 = [[0, -1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    g2 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, -1], [0, 0, 1, -1]]
    s = [[0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [1, 0, 0, 0]]
    G2 = generate_group([g1, g2, s], 4)
    assert len(G2) == 36
    char_norm = sum(sum(M[i][i] for i in range(4)) ** 2 for M in G2)
    assert char_norm == 36
    B4 = [[2, -1, 0, 0], [-1, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]
    for g in [g1, g2, s]:
        assert mat_mul(mat_mul(transpose(g), B4), g) == B4
    dim_G2 = quad_equivariant_dim([g1, g2, s], 4)
    assert dim_G2 == 1
    assert Fraction(len(G2), math.factorial(4)) == Fraction(3, 2) < 2
    print("  PASS (G2, n=4): |G2|=36, <chi,chi>=1, dim Hom(Sym^2 V, V)=1, |G2|/4!=3/2 < 2.")

    # 4b. H_n = D3 x C2 in GL(n, Z), order 12, for n = 3, 4, 5, 6
    for n in [3, 4, 5, 6]:
        R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        R[0][0], R[0][1], R[1][0], R[1][1] = 0, -1, 1, -1
        J = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        J[0][0], J[0][1], J[1][0], J[1][1] = 0, 1, 1, 0
        T = [[(1 if i < 2 else -1) if i == j else 0 for j in range(n)] for i in range(n)]
        Hn = generate_group([R, J, T], n)
        assert len(Hn) == 12
        dim_Hn = quad_equivariant_dim([R, J, T], n)
        assert dim_Hn == 1
        ratio = Fraction(len(Hn), math.factorial(n))
        if n >= 4:
            assert ratio < 2
    print("  PASS (H_n, n=3..6): |H_n|=12, dim Hom(Sym^2 V, V)=1, |H_n|/n! < 2 for n >= 4.")

    # 4c. Primitive coupled irreducible S5 on V_{(3,2)} in GL(5, Z), order 120
    Ms = [
        [0, 0, -1, 1, -1],
        [0, 0, 0, 1, 0],
        [0, 0, 1, 0, 0],
        [0, 1, 0, 0, 0],
        [-1, 1, -1, 0, 0],
    ]
    Mc = [
        [0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0],
        [0, 0, 1, 0, 0],
        [0, 0, 0, 1, 0],
    ]
    S5 = generate_group([Ms, Mc], 5)
    assert len(S5) == 120
    char_norm_S5 = sum(sum(M[i][i] for i in range(5)) ** 2 for M in S5)
    assert char_norm_S5 == 120
    dim_S5 = quad_equivariant_dim([Ms, Mc], 5)
    assert dim_S5 == 1
    assert Fraction(len(S5), math.factorial(5)) == 1 < 2
    print("  PASS (S5 on V_(3,2), n=5): |S5|=120, <chi,chi>=1, dim Hom(Sym^2 V, V)=1, |S5|/5!=1 < 2.")


def main() -> int:
    check_hygiene()
    check_lean_compile_and_axioms()
    check_computational()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
