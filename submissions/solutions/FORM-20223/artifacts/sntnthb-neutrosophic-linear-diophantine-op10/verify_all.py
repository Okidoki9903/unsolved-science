#!/usr/bin/env python3
"""
Independent verification and audit script for Open Problem 10 of
Basheer, Ahmad, and Ali (JNFS 3(2), 2022, DOI: 10.54216/jnfs.030204):
Linear Diophantine Equations in the n-Cyclic Refined Neutrosophic Ring Z_n(I).

Stdlib-only, portable across OSes.
"""

import os
import pathlib
import random
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LEAN_FILE = HERE / "NeutrosophicLinearDiophantine.lean"


# ---------------------------------------------------------------------------
# 1. Exact arithmetic in Z_n(I) and Z x Z[C_n]
# ---------------------------------------------------------------------------

def nr_add(A, B):
    return (A[0] + B[0], [a + b for a, b in zip(A[1], B[1])])


def nr_neg(A):
    return (-A[0], [-a for a in A[1]])


def nr_sub(A, B):
    return nr_add(A, nr_neg(B))


def nr_smul(s, A):
    return (s * A[0], [s * a for a in A[1]])


def nr_mul(A, B):
    n = len(A[1])
    s = A[0] * B[0]
    ind = []
    for r in range(n):
        acc = A[0] * B[1][r] + A[1][r] * B[0]
        for i in range(n):
            j = (r + 2 * n - i - 1) % n
            acc += A[1][i] * B[1][j]
        ind.append(acc)
    return (s, ind)


def phi(A):
    n = len(A[1])
    cgr = [A[0] + A[1][n - 1]] + [A[1][k - 1] for k in range(1, n)]
    return (A[0], cgr)


def psi(a0, alpha):
    n = len(alpha)
    ind = [alpha[r + 1] for r in range(n - 1)] + [alpha[0] - a0]
    return (a0, ind)


def cgr_mul(u, v):
    n = len(u)
    return [sum(u[j] * v[(r + n - j) % n] for j in range(n)) for r in range(n)]


def circulant(alpha):
    n = len(alpha)
    return [[alpha[(r + n - c) % n] for c in range(n)] for r in range(n)]


# ---------------------------------------------------------------------------
# 2. Constructive Column-Echelon Integer Linear System Solver
# ---------------------------------------------------------------------------

def egcd(a, b):
    if b == 0:
        return (-a, -1, 0) if a < 0 else (a, 1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def matmul(A, B):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(c)] for i in range(r)]


def matvec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def col_echelon(M):
    r = len(M)
    k = len(M[0]) if r > 0 else 0
    H = [row[:] for row in M]
    U = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    Uinv = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    pivots = []
    p = 0
    for i in range(r):
        if p >= k:
            pivots.append(None)
            continue
        for j in range(p + 1, k):
            a, b = H[i][p], H[i][j]
            if b == 0:
                continue
            g, s, t = egcd(a, b)
            ap, bp = a // g, b // g
            assert s * ap + t * bp == 1
            for row in range(r):
                hp, hj = H[row][p], H[row][j]
                H[row][p] = hp * s + hj * t
                H[row][j] = hp * (-bp) + hj * ap
            for row in range(k):
                up, uj = U[row][p], U[row][j]
                U[row][p] = up * s + uj * t
                U[row][j] = up * (-bp) + uj * ap
            for col in range(k):
                vp, vj = Uinv[p][col], Uinv[j][col]
                Uinv[p][col] = ap * vp + bp * vj
                Uinv[j][col] = (-t) * vp + s * vj
        if H[i][p] != 0:
            pivots.append(p)
            p += 1
        else:
            pivots.append(None)
    assert H == matmul(M, U)
    I_k = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    assert matmul(U, Uinv) == I_k and matmul(Uinv, U) == I_k
    return H, U, Uinv, pivots, p


def solve_int_system(M, b):
    H, U, Uinv, pivots, p = col_echelon(M)
    r, k = len(M), len(M[0])
    y = [0] * k
    for i in range(r):
        piv = pivots[i]
        if piv is None:
            s = sum(H[i][c] * y[c] for c in range(p))
            if s != b[i]:
                return None
        else:
            s = sum(H[i][c] * y[c] for c in range(piv))
            rem = b[i] - s
            if rem % H[i][piv] != 0:
                return None
            y[piv] = rem // H[i][piv]
    x0 = matvec(U, y)
    assert matvec(M, x0) == b
    basis = [[U[row][col] for row in range(k)] for col in range(p, k)]
    for v in basis:
        assert matvec(M, v) == [0] * r
    return x0, basis, Uinv, p


def solve_neutrosophic_linear_diophantine(A_list, C):
    n = len(C[1])
    m = len(A_list)
    M_scalar = [[phi(A)[0] for A in A_list]]
    b_scalar = [phi(C)[0]]
    res_s = solve_int_system(M_scalar, b_scalar)
    if res_s is None:
        return None
    blocks = [circulant(phi(A)[1]) for A in A_list]
    M_cgr = [[blocks[j][r][c] for j in range(m) for c in range(n)] for r in range(n)]
    b_cgr = phi(C)[1]
    res_c = solve_int_system(M_cgr, b_cgr)
    if res_c is None:
        return None
    x0_s, bas_s, _, _ = res_s
    x0_c, bas_c, _, _ = res_c
    particular = [psi(x0_s[j], x0_c[j * n : (j + 1) * n]) for j in range(m)]
    basis = []
    for vs in bas_s:
        basis.append([psi(vs[j], [0] * n) for j in range(m)])
    for vc in bas_c:
        basis.append([psi(0, vc[j * n : (j + 1) * n]) for j in range(m)])
    return particular, basis


def eval_equation(A_list, X_list):
    n = len(A_list[0][1])
    acc = (0, [0] * n)
    for A, X in zip(A_list, X_list):
        acc = nr_add(acc, nr_mul(A, X))
    return acc


# ---------------------------------------------------------------------------
# 3. Mathematical Verification Battery
# ---------------------------------------------------------------------------

def run_math_tests():
    rng = random.Random(20261221)

    # Test 3a: Ring isomorphism Phi / Psi for n = 1..6
    for n in range(1, 7):
        for _ in range(30):
            A = (rng.randint(-5, 5), [rng.randint(-5, 5) for _ in range(n)])
            B = (rng.randint(-5, 5), [rng.randint(-5, 5) for _ in range(n)])
            a0, al = phi(A)
            b0, be = phi(B)
            assert psi(a0, al) == A
            assert phi(nr_add(A, B)) == (a0 + b0, [x + y for x, y in zip(al, be)])
            assert phi(nr_mul(A, B)) == (a0 * b0, cgr_mul(al, be))
    print("[PASS] Ring isomorphism Z_n(I) ~= Z x Z[C_n] verified for n = 1..6")

    # Test 3b: Solvable linear Diophantine equations for n = 1..6, m = 1..4
    for n in range(1, 7):
        for m in range(1, 5):
            for _ in range(10):
                A_list = [(rng.randint(-4, 4), [rng.randint(-4, 4) for _ in range(n)]) for _ in range(m)]
                X_true = [(rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)]) for _ in range(m)]
                C = eval_equation(A_list, X_true)
                res = solve_neutrosophic_linear_diophantine(A_list, C)
                assert res is not None, f"Expected solvable for n={n}, m={m}"
                part, basis = res
                assert eval_equation(A_list, part) == C
                zero_nr = (0, [0] * n)
                for bv in basis:
                    assert eval_equation(A_list, bv) == zero_nr
                # Random linear combination of basis vectors stays a solution
                coeffs = [rng.randint(-3, 3) for _ in range(len(basis))]
                X_comb = part[:]
                for t_k, bv in zip(coeffs, basis):
                    X_comb = [nr_add(x, nr_smul(t_k, b)) for x, b in zip(X_comb, bv)]
                assert eval_equation(A_list, X_comb) == C
    print("[PASS] Constructive solver & general solution parameterization verified for n = 1..6, m = 1..4")

    # Test 3c: Universal Bezout/GCD counterexample for n = 2..12
    for n in range(2, 13):
        # Smallest prime factor p of n
        p = next(d for d in range(2, n + 1) if n % d == 0)
        p_elem = [p] + [0] * (n - 1)
        one_minus_g = [1, -1] + [0] * (n - 2)
        A = psi(1, p_elem)
        B = psi(0, one_minus_g)
        C = (1, [0] * n)
        assert solve_neutrosophic_linear_diophantine([A, B], C) is None, (
            f"Universal counterexample should be unsolvable for n={n}, p={p}"
        )
        # Meanwhile, multiplying C by norm-compatible target (1, 1 + g + ... + g^{n-1}) IS solvable
        C_solv = psi(1, [1] * n)
        res = solve_neutrosophic_linear_diophantine([A, B], C_solv)
        assert res is not None
        assert eval_equation([A, B], res[0]) == C_solv
    print("[PASS] Universal Bezout/GCD obstruction counterexample verified for n = 2..12")

    # Test 3d: Linear congruence reduction A*X == B (mod M)
    for n in range(1, 5):
        A = (rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
        M = (rng.randint(-3, 3), [rng.randint(-3, 3) for _ in range(n)])
        X_true = (rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)])
        Q_true = (rng.randint(-2, 2), [rng.randint(-2, 2) for _ in range(n)])
        B = nr_sub(nr_mul(A, X_true), nr_mul(M, Q_true))
        res = solve_neutrosophic_linear_diophantine([A, nr_neg(M)], B)
        assert res is not None
        X_sol, Q_sol = res[0]
        assert nr_sub(nr_mul(A, X_sol), B) == nr_mul(M, Q_sol)
    print("[PASS] Linear congruence reduction verified for n = 1..4")


# ---------------------------------------------------------------------------
# 4. Lean 4 Compilation, Axiom Check & Banned-Token Audit
# ---------------------------------------------------------------------------

def find_lean_exe():
    exe = shutil.which("lean")
    if exe:
        return exe
    home = pathlib.Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate Lean 4 binary on PATH or in ~/.elan/toolchains")


def run_lean_and_audit():
    lean_exe = find_lean_exe()
    proc = subprocess.run(
        [lean_exe, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with code {proc.returncode}")
    if "warning:" in proc.stdout or "warning:" in proc.stderr:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError("Lean compilation produced warnings")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "NeutrosophicLinearDiophantine.solveNeutrosophicLinearDiophantine_none_iff",
        "NeutrosophicLinearDiophantine.solveNeutrosophicLinearDiophantine_some_spec",
        "NeutrosophicLinearDiophantine.linearCongruence_iff_linearDiophantine",
        "NeutrosophicLinearDiophantine.bezoutCriterion_iff_n_eq_one",
    ]
    out = proc.stdout
    for thm in expected_theorems:
        marker = f"'{thm}' depends on axioms: ["
        idx = out.find(marker)
        assert idx != -1, f"Missing #print axioms output for {thm}"
        end = out.find("]", idx)
        raw = out[idx + len(marker) : end]
        used = {tok.strip() for tok in raw.split(",") if tok.strip()}
        extra = used - allowed_axioms
        assert not extra, f"Forbidden axioms in {thm}: {extra}"
    print("[PASS] Lean 4 compilation succeeded with zero warnings and standard axioms only")

    # Banned token audit across all deliverable text files
    banned_all = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "assumed_core_" + "step",
        "C:" + "\\",
    ]
    banned_lean_only = [
        "axiom ",
        "macro ",
        "macro_rules",
        "elab ",
        "unsafe ",
        "opaque ",
    ]
    for path in sorted(HERE.iterdir()):
        if not path.is_file() or path.suffix not in {".lean", ".md", ".py"}:
            continue
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_all:
            assert tok.lower() not in lower, f"Banned token found in {path.name}: {tok}"
        if path.suffix == ".lean":
            for tok in banned_lean_only:
                assert tok not in text, f"Forbidden Lean construct in {path.name}: {tok}"
            for line in text.splitlines():
                assert not line.strip().startswith("import "), (
                    f"External import found in {path.name}: {line}"
                )
    print("[PASS] Banned-token and zero-import audit passed on all files")


if __name__ == "__main__":
    run_math_tests()
    run_lean_and_audit()
    print("ALL CHECKS PASSED")
