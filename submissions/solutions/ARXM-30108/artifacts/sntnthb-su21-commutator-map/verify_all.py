#!/usr/bin/env python3
"""
Independent verification script for ARXM-30108 (Question 9 of Hofmann & Morris 2015,
arXiv:1506.06852v2):
  "Is every element in an arbitrary real semisimple Lie algebra a bracket?"
Resolution: NO (counterexample Z0 = diag(i, i, -2i) in su(2, 1)).

Portable, stdlib-only Python 3 script.
"""

import math
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "ProLieQ9.lean"
REPORT_FILE = ROOT / "REPORT.md"

EXPECTED_THEOREMS = [
    "ProLieQ9.cubic_has_root",
    "ProLieQ9.det_zero_exists_nonzero_kernel",
    "ProLieQ9.su21_comm",
    "ProLieQ9.mComm_jacobi",
    "ProLieQ9.killingForm_eq_six_tr",
    "ProLieQ9.killingForm_nondegenerate",
    "ProLieQ9.su21_posDef_not_bracket",
    "ProLieQ9.su21_Z0_not_bracket",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> Path:
    exe_name = "lean.exe" if os.name == "nt" else "lean"
    elan_bin = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / exe_name
    )
    if elan_bin.is_file():
        return elan_bin
    found = shutil.which("lean")
    if found:
        return Path(found)
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def audit_lean_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ...
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)

    banned_tokens = [
        "im" + "port ",
        "sor" + "ry",
        "ad" + "mit",
        "ax" + "iom ",
        "native_" + "decide",
        "implemented_" + "by",
        "so" + "rryAx",
        "#ev" + "al",
    ]
    for tok in banned_tokens:
        if tok in stripped:
            raise AssertionError(f"Banned token found in {LEAN_FILE.name}: {tok!r}")

    for thm in EXPECTED_THEOREMS:
        short = thm.split(".")[-1]
        if f"#print axioms {short}" not in text:
            raise AssertionError(f"Missing `#print axioms {short}` in {LEAN_FILE.name}")

    lines = text.splitlines()
    print(f"[PASS] Lean hygiene audit: {LEAN_FILE.name} ({len(lines)} lines), zero banned tokens, zero imports.")


def audit_report_hygiene() -> None:
    if not REPORT_FILE.is_file():
        raise AssertionError(f"Missing {REPORT_FILE.name}")
    text = REPORT_FILE.read_text(encoding="utf-8")
    banned_report = [
        "\\" + "mathscr",
        "\\" + "operatorname",
        "C:\\" + "Users",
        "/home" + "/",
    ]
    for tok in banned_report:
        if tok in text:
            raise AssertionError(f"Banned token in {REPORT_FILE.name}: {tok!r}")
    print(f"[PASS] Report hygiene audit: {REPORT_FILE.name} ({len(text.splitlines())} lines).")


def compile_and_audit_lean() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [str(lean_exe), str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr/warnings from Lean:\n{proc.stderr}")

    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    seen = {}
    for ln in out_lines:
        if "warning:" in ln.lower() or "error:" in ln.lower():
            raise AssertionError(f"Unexpected diagnostic from Lean: {ln}")
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", ln)
        if m:
            thm = m.group(1)
            ax_str = m.group(2).strip()
            axioms = {a.strip() for a in ax_str.split(",") if a.strip()} if ax_str else set()
            if not axioms.issubset(ALLOWED_AXIOMS):
                raise AssertionError(f"Disallowed axioms for {thm}: {axioms}")
            seen[thm] = axioms
        elif re.match(r"^'([^']+)' does not depend on any axioms$", ln):
            thm = re.match(r"^'([^']+)'", ln).group(1)
            seen[thm] = set()
        else:
            raise AssertionError(f"Unexpected output line from Lean: {ln}")

    for thm in EXPECTED_THEOREMS:
        if thm not in seen:
            raise AssertionError(f"Missing axiom report for {thm}")

    print(f"[PASS] Lean 4.36.0 compilation exited 0 with zero warnings; all {len(EXPECTED_THEOREMS)} theorems audited.")


# --- Independent Python Mathematical & Numerical Verification ---

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def matadd(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def matsub(A, B):
    return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]


def comm(A, B):
    return matsub(matmul(A, B), matmul(B, A))


def conjT(A):
    return [[A[j][i].conjugate() for j in range(3)] for i in range(3)]


def trace(A):
    return A[0][0] + A[1][1] + A[2][2]


def matnorm(A):
    return math.sqrt(sum(abs(A[i][j]) ** 2 for i in range(3) for j in range(3)))


def to_su21(p):
    a, b, c, d, u1, u2, v1, v2 = p
    return [
        [complex(0, a), complex(b, c), complex(u1, u2)],
        [complex(-b, c), complex(0, d), complex(v1, v2)],
        [complex(u1, -u2), complex(v1, -v2), complex(0, -(a + d))],
    ]


def from_su21(M):
    return [
        M[0][0].imag, M[0][1].real, M[0][1].imag, M[1][1].imag,
        M[0][2].real, M[0][2].imag, M[1][2].real, M[1][2].imag,
    ]


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def adj3(M):
    return [
        [M[1][1] * M[2][2] - M[1][2] * M[2][1], -(M[0][1] * M[2][2] - M[0][2] * M[2][1]), M[0][1] * M[1][2] - M[0][2] * M[1][1]],
        [-(M[1][0] * M[2][2] - M[1][2] * M[2][0]), M[0][0] * M[2][2] - M[0][2] * M[2][0], -(M[0][0] * M[1][2] - M[0][2] * M[1][0])],
        [M[1][0] * M[2][1] - M[1][1] * M[2][0], -(M[0][0] * M[2][1] - M[0][1] * M[2][0]), M[0][0] * M[1][1] - M[0][1] * M[1][0]],
    ]


def det_nxn(M):
    n = len(M)
    A = [list(row) for row in M]
    det = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-12:
            return 0.0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return det


def run_algebraic_checks() -> None:
    J = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    Z0 = [[1j, 0, 0], [0, 1j, 0], [0, 0, -2j]]

    def is_su21(M, tol=1e-9):
        return (
            matnorm(matadd(matmul(conjT(M), J), matmul(J, M))) < tol
            and abs(trace(M)) < tol
        )

    assert is_su21(Z0), "Z0 must lie in su(2, 1)"

    # 1. Killing form & semisimplicity check
    basis = [to_su21([1.0 if i == k else 0.0 for i in range(8)]) for k in range(8)]
    for B in basis:
        assert is_su21(B)
    ad_mats = []
    for k in range(8):
        cols = [from_su21(comm(basis[k], basis[j])) for j in range(8)]
        ad_mats.append([[cols[j][i] for j in range(8)] for i in range(8)])
    K = [
        [sum(ad_mats[i][r][c] * ad_mats[j][c][r] for r in range(8) for c in range(8)) for j in range(8)]
        for i in range(8)
    ]
    for i in range(8):
        for j in range(8):
            tr_ij = trace(matmul(basis[i], basis[j]))
            assert abs(tr_ij.imag) < 1e-12
            assert abs(K[i][j] - 6.0 * tr_ij.real) < 1e-12
    detK = round(det_nxn(K))
    assert detK == 322486272, f"Unexpected det(K) = {detK}"

    # 2. Verify Z0 is a sum of TWO commutators in su(2, 1):
    #    Z0 = [e6, (1/2) e5] + [e8, (1/2) e7]
    e5, e6, e7, e8 = basis[4], basis[5], basis[6], basis[7]
    half_e5 = [[0.5 * x for x in row] for row in e5]
    half_e7 = [[0.5 * x for x in row] for row in e7]
    two_bracket_sum = matadd(comm(e6, half_e5), comm(e8, half_e7))
    assert matnorm(matsub(two_bracket_sum, Z0)) < 1e-12

    # 3. Verify witness W = i*c*I - 3*i*w*w^* * J on 100 random X in su(2, 1)
    rng = random.Random(2026)
    for _ in range(100):
        p = [rng.uniform(-2.0, 2.0) for _ in range(8)]
        a, b, c, d, u1, u2, v1, v2 = p
        X = to_su21(p)
        p1 = -(a * a + a * d + d * d) - (b * b + c * c) + (u1 * u1 + u2 * u2 + v1 * v1 + v2 * v2)
        p0 = (
            -(a * d * (a + d))
            + (a + d) * (b * b + c * c)
            + d * (u1 * u1 + u2 * u2)
            + a * (v1 * v1 + v2 * v2)
            + 2.0 * (b * (u2 * v1 - u1 * v2) - c * (u1 * v1 + u2 * v2))
        )

        # Check charpoly identity at s = 1.37
        s_test = 1.37
        M_test = [[(s_test if i == j else 0) - 1j * X[i][j] for j in range(3)] for i in range(3)]
        val_det = det3(M_test)
        assert abs(val_det.imag) < 1e-10
        assert abs(val_det.real - (s_test**3 + p1 * s_test + p0)) < 1e-9

        # Find a real root s of s^3 + p1*s + p0 = 0 by bisection
        f = lambda x: x**3 + p1 * x + p0
        M_bnd = 1.0 + abs(p1) + abs(p0)
        lo, hi = -M_bnd, M_bnd
        assert f(lo) <= 0 <= f(hi)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if f(mid) <= 0:
                lo = mid
            else:
                hi = mid
        s = 0.5 * (lo + hi)
        M = [[(s if i == j else 0) - 1j * X[i][j] for j in range(3)] for i in range(3)]
        adjM = adj3(M)
        cols = [[adjM[r][col] for r in range(3)] for col in range(3)]
        w = max(cols, key=lambda v: sum(abs(z) ** 2 for z in v))
        w_norm = math.sqrt(sum(abs(z) ** 2 for z in w))
        assert w_norm > 1e-12
        w = [z / w_norm for z in w]

        # Build witness W
        c_val = abs(w[0]) ** 2 + abs(w[1]) ** 2 - abs(w[2]) ** 2
        signs = [1.0, 1.0, -1.0]
        W = [
            [
                (1j * c_val if i == j else 0j) - 3j * w[i] * w[j].conjugate() * signs[j]
                for j in range(3)
            ]
            for i in range(3)
        ]
        assert is_su21(W, tol=1e-7)
        assert matnorm(comm(X, W)) < 1e-7
        tr_ZW = trace(matmul(Z0, W))
        expected = 3.0 * (abs(w[0]) ** 2 + abs(w[1]) ** 2 + 2.0 * abs(w[2]) ** 2)
        assert abs(tr_ZW.imag) < 1e-7
        assert abs(tr_ZW.real - expected) < 1e-7
        assert tr_ZW.real >= 3.0 - 1e-7

    print("[PASS] Independent Python verification: Killing form det(K)=322486272, 2-bracket decomposition, and 100 random centralizer witnesses.")


def main() -> int:
    audit_lean_hygiene()
    audit_report_hygiene()
    compile_and_audit_lean()
    run_algebraic_checks()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
