#!/usr/bin/env python3
"""
Standalone stdlib-only verification script for EvolutionRotaBaxter.lean
(Resolution of Question 39 Part 1 (q:rb) of arXiv:2610.22248).
"""

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "EvolutionRotaBaxter.lean"


def evo_mul(M, x, y):
    n = len(M)
    return [sum(x[i] * y[i] * M[k][i] for i in range(n)) for k in range(n)]


def mat_vec(R, x):
    n = len(R)
    return [sum(R[k][i] * x[i] for i in range(n)) for k in range(n)]


def is_rb_basis(M, R, lam):
    """Check Rota-Baxter identity of weight lam on all basis pairs (e_i, e_j)."""
    n = len(M)
    basis = [[1 if k == i else 0 for k in range(n)] for i in range(n)]
    for i in range(n):
        ei = basis[i]
        Rei = mat_vec(R, ei)
        for j in range(i, n):
            ej = basis[j]
            Rej = mat_vec(R, ej)
            lhs = evo_mul(M, Rei, Rej)
            t1 = evo_mul(M, Rei, ej)
            t2 = evo_mul(M, ei, Rej)
            t3 = [lam * v for v in evo_mul(M, ei, ej)]
            rhs = mat_vec(R, [t1[k] + t2[k] + t3[k] for k in range(n)])
            if lhs != rhs:
                return False
    return True


def is_rb_modp(M, R, lam, p):
    """Check Rota-Baxter identity of weight lam mod p on all basis pairs."""
    n = len(M)
    for i in range(n):
        for j in range(i, n):
            for k in range(n):
                lhs = sum(R[m][i] * R[m][j] * M[k][m] for m in range(n)) % p
                rhs = 0
                for r in range(n):
                    inner = R[j][i] * M[r][j] + R[i][j] * M[r][i]
                    if i == j:
                        inner += lam * M[r][i]
                    rhs = (rhs + R[k][r] * inner) % p
                if lhs != rhs:
                    return False
    return True


def mat_from_uw(p, q, r, s):
    return [
        [(p + q + r + s) / 2, (p + q - r - s) / 2],
        [(p - q + r - s) / 2, (p - q - r + s) / 2],
    ]


def check_rational_theorems():
    print("[1/5] Exact rational (Q) verification of A1 = A(3,1), A2 = A(3,-2), and lifts...")
    M1 = [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(3)]]
    M2 = [[Fraction(3), Fraction(-2)], [Fraction(-2), Fraction(3)]]

    # Determinants & identical complete graph K_2^o
    det1 = M1[0][0] * M1[1][1] - M1[0][1] * M1[1][0]
    det2 = M2[0][0] * M2[1][1] - M2[0][1] * M2[1][0]
    assert det1 == 8 and det2 == 5
    for k in range(2):
        for i in range(2):
            assert M1[k][i] != 0 and M2[k][i] != 0

    # Weight 0 on A1: entire 1D line t * [[1,-1],[1,-1]]
    for t in [Fraction(0), Fraction(1), Fraction(-3, 7), Fraction(11, 5)]:
        Rt = [[t, -t], [t, -t]]
        assert is_rb_basis(M1, Rt, Fraction(0))
        # Also verify R^2 = 0
        R2 = [[sum(Rt[a][m] * Rt[m][b] for m in range(2)) for b in range(2)] for a in range(2)]
        assert R2 == [[0, 0], [0, 0]]

    # Weight lam != 0 on A2: all 8 explicit rational operators
    for lam in [Fraction(1), Fraction(2), Fraction(-5, 3)]:
        c = Fraction(3)
        ops = [
            [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            [[-lam, Fraction(0)], [Fraction(0), -lam]],
            mat_from_uw(Fraction(0), Fraction(0), lam / c, -lam),
            mat_from_uw(Fraction(0), Fraction(0), -lam / c, -lam),
            mat_from_uw(-lam, Fraction(0), lam / c, Fraction(0)),
            mat_from_uw(-lam, Fraction(0), -lam / c, Fraction(0)),
            mat_from_uw(-lam / 2, (c * lam) / 2, lam / (2 * c), -lam / 2),
            mat_from_uw(-lam / 2, -(c * lam) / 2, -lam / (2 * c), -lam / 2),
        ]
        # Distinctness
        tuples = {tuple(tuple(row) for row in op) for op in ops}
        assert len(tuples) == 8, f"Expected 8 distinct operators, got {len(tuples)}"
        for op in ops:
            assert is_rb_basis(M2, op, lam)
        # On A1, only the first two (0 and -lam*I) are Rota-Baxter
        assert is_rb_basis(M1, ops[0], lam)
        assert is_rb_basis(M1, ops[1], lam)
        for op in ops[2:]:
            assert not is_rb_basis(M1, op, lam)

    # All-dimension lifting m = 1, 2 (dimensions 3, 4)
    for m in [1, 2]:
        n = m + 2
        L1 = [[Fraction(0)] * n for _ in range(n)]
        L2 = [[Fraction(0)] * n for _ in range(n)]
        for k in range(2):
            for i in range(2):
                L1[k][i] = M1[k][i]
                L2[k][i] = M2[k][i]
        for j in range(2, n):
            L1[j][j] = Fraction(1)
            L2[j][j] = Fraction(1)
        R_lift = [[Fraction(0)] * n for _ in range(n)]
        R_lift[0][0], R_lift[0][1], R_lift[1][0], R_lift[1][1] = Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)
        assert is_rb_basis(L1, R_lift, Fraction(0))
        assert not is_rb_basis(L2, R_lift, Fraction(0))
    print("  OK: exact rational checks passed.")


def check_finite_fields():
    print("[2/5] Exhaustive finite-field verification over F_3, F_5, F_7...")
    M1 = [[3, 1], [1, 3]]
    M2 = [[3, -2], [-2, 3]]

    # Over F_7: exhaustive enumeration of all 7^4 = 2401 matrices
    p = 7
    c1_0 = c1_1 = c2_0 = c2_1 = 0
    for a in range(p):
        for b in range(p):
            for c in range(p):
                for d in range(p):
                    R = [[a, b], [c, d]]
                    if is_rb_modp(M1, R, 0, p):
                        c1_0 += 1
                    if is_rb_modp(M1, R, 1, p):
                        c1_1 += 1
                    if is_rb_modp(M2, R, 0, p):
                        c2_0 += 1
                    if is_rb_modp(M2, R, 1, p):
                        c2_1 += 1
    assert (c1_0, c1_1, c2_0, c2_1) == (7, 2, 1, 8), (
        f"Unexpected F_7 counts: {(c1_0, c1_1, c2_0, c2_1)}"
    )

    # Sharpness witness for Theorem 5: 2-cycle over F_3 has nonzero weight-0 RB operator diag(1, 2)
    M_cyc = [[0, 1], [1, 0]]
    assert is_rb_modp(M_cyc, [[1, 0], [0, 2]], 0, 3)
    # Over F_5 (2^2 = 4 != 1 mod 5): 2-cycle has ONLY R = 0
    cnt_cyc5 = 0
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    if is_rb_modp(M_cyc, [[a, b], [c, d]], 0, 5):
                        cnt_cyc5 += 1
    assert cnt_cyc5 == 1, f"Expected 1 weight-0 RB on 2-cycle over F_5, got {cnt_cyc5}"
    print("  OK: F_7 counts (7, 2, 1, 8), F_3 2-cycle witness, and F_5 rigidity verified.")


def check_hygiene():
    print("[3/5] Auditing deliverables for zero imports and zero banned tokens...")
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import at line {lineno}: {line}"

    # Dynamically construct banned tokens so self-audit never trips on itself
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "assumed_" + "core_step",
        "C:" + "\\",
    ]
    lean_extra_banned = [
        r"\bma" + r"cro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
        r"^\s*ax" + r"iom\b",
    ]

    files_to_audit = [
        HERE / "EvolutionRotaBaxter.lean",
        HERE / "verify_all.py",
        HERE / "lean-toolchain",
    ]
    for name in ["README.md", "REPORT.md"]:
        p = HERE / name
        if p.exists():
            files_to_audit.append(p)

    for fpath in files_to_audit:
        txt = fpath.read_text(encoding="utf-8")
        low = txt.lower()
        for tok in banned:
            assert tok.lower() not in low, f"Banned token found in {fpath.name}"
        if fpath.suffix == ".lean":
            for pat in lean_extra_banned:
                assert not re.search(pat, txt, re.M), f"Banned Lean syntax {pat} in {fpath.name}"
    print("  OK: hygiene and zero-import audit passed.")


def find_lean_executable():
    found = shutil.which("lean")
    if found:
        return found
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    raise RuntimeError("Could not locate Lean 4 executable on PATH or in ~/.elan")


def check_lean_build():
    print("[4/5] Compiling EvolutionRotaBaxter.lean with Lean 4...")
    lean_exe = find_lean_executable()
    res = subprocess.run(
        [lean_exe, "EvolutionRotaBaxter.lean"],
        cwd=HERE,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean exited with code {res.returncode}")
    assert res.stderr.strip() == "", f"Unexpected Lean stderr:\n{res.stderr}"

    print("[5/5] Verifying #print axioms output...")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [l.strip() for l in res.stdout.splitlines() if "depends on axioms:" in l]
    assert len(axiom_lines) == 11, f"Expected 11 axiom reports, got {len(axiom_lines)}"
    for line in axiom_lines:
        m = re.search(r"depends on axioms: \[(.*)\]", line)
        assert m, f"Could not parse axiom line: {line}"
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        assert used.issubset(allowed), f"Non-standard axioms used in {line}"
        print(f"  {line}")
    print("  OK: Lean 4 kernel verified all 11 theorems with standard axioms only.")


def main():
    check_rational_theorems()
    check_finite_fields()
    check_hygiene()
    check_lean_build()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
