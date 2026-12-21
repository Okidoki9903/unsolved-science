#!/usr/bin/env python3
"""Independent stdlib-only verification for Question 17 (q:radicals) of arXiv:2610.22248."""

from fractions import Fraction
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Question17RadicalsDetectability.lean"


def mat_inv_mod(M, p):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], p - 2, p)
        A[col] = [(x * inv) % p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [(A[r][c] - fac * A[col][c]) % p for c in range(2 * n)]
    return [row[n:] for row in A]


def mat_det_mod(M, p):
    n = len(M)
    A = [row[:] for row in M]
    d = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            d = (-d) % p
        d = (d * A[col][col]) % p
        inv = pow(A[col][col], p - 2, p)
        for r in range(col + 1, n):
            fac = (A[r][col] * inv) % p
            for c in range(col, n):
                A[r][c] = (A[r][c] - fac * A[col][c]) % p
    return d


def evo_mul(Om, x, y):
    n = len(Om)
    return [sum(x[j] * y[j] * Om[i][j] for j in range(n)) for i in range(n)]


def check_4d_exact_Q():
    F = Fraction
    Om1 = [
        [F(1), F(-1), F(1), F(-1)],
        [F(1), F(-1), F(1), F(-1)],
        [F(1), F(-1), F(-1), F(1)],
        [F(1), F(-1), F(-1), F(1)],
    ]
    Om2 = [
        [F(1), F(-1), F(1), F(-1)],
        [F(1), F(-1), F(-1), F(1)],
        [F(1), F(-1), F(1), F(-1)],
        [F(1), F(-1), F(-1), F(1)],
    ]
    Om3 = [
        [F(1), F(1), F(1), F(1)],
        [F(1), F(-1), F(1), F(1)],
        [F(1), F(1), F(-1), F(1)],
        [F(1), F(1), F(1), F(-1)],
    ]
    # A1: u1=(1,1,1,1), w1=(1,1,-1,-1); (A1^2)^2 = 0
    u1 = [F(1), F(1), F(1), F(1)]
    w1 = [F(1), F(1), F(-1), F(-1)]
    assert evo_mul(Om1, u1, u1) == [F(0)] * 4
    assert evo_mul(Om1, u1, w1) == [F(0)] * 4
    assert evo_mul(Om1, w1, w1) == [F(0)] * 4

    # A2: u2=(1,1,1,1), w2=(1,-1,1,-1); u2*w2 = 2*(u2+w2), idempotent v=(1/2,0,1/2,0)
    u2 = [F(1), F(1), F(1), F(1)]
    w2 = [F(1), F(-1), F(1), F(-1)]
    assert evo_mul(Om2, u2, w2) == [F(4), F(0), F(4), F(0)]
    v = [F(1, 2), F(0), F(1, 2), F(0)]
    assert evo_mul(Om2, v, v) == v

    # A3: explicit inverse check
    Om3_inv = [
        [F(-1, 2), F(1, 2), F(1, 2), F(1, 2)],
        [F(1, 2), F(-1, 2), F(0), F(0)],
        [F(1, 2), F(0), F(-1, 2), F(0)],
        [F(1, 2), F(0), F(0), F(-1, 2)],
    ]
    for i in range(4):
        for j in range(4):
            val = sum(Om3[i][k] * Om3_inv[k][j] for k in range(4))
            assert val == (F(1) if i == j else F(0))
    print("[PASS] Exact Q algebraic checks for (A1, A2, A3)")


def check_4d_exhaustive_Fp(primes=(3, 5, 7)):
    for p in primes:
        Om1 = [[1, p - 1, 1, p - 1], [1, p - 1, 1, p - 1], [1, p - 1, p - 1, 1], [1, p - 1, p - 1, 1]]
        Om2 = [[1, p - 1, 1, p - 1], [1, p - 1, p - 1, 1], [1, p - 1, 1, p - 1], [1, p - 1, p - 1, 1]]
        Om3 = [[1, 1, 1, 1], [1, p - 1, 1, 1], [1, 1, p - 1, 1], [1, 1, 1, p - 1]]
        assert mat_det_mod(Om3, p) != 0
        cols = []
        for v in itertools.product(range(p), repeat=4):
            for x in v:
                if x != 0:
                    if x == 1:
                        cols.append(v)
                    break
        adj = {i: set() for i in range(len(cols))}
        for i in range(len(cols)):
            u = cols[i]
            for j in range(i + 1, len(cols)):
                v = cols[j]
                if (u[0] * v[0] - u[1] * v[1]) % p == 0 and (u[2] * v[2] - u[3] * v[3]) % p == 0:
                    adj[i].add(j)
                    adj[j].add(i)
        G1, G2 = set(), set()
        for i in range(len(cols)):
            for j in adj[i]:
                if j <= i:
                    continue
                cij = adj[i] & adj[j]
                for k in cij:
                    if k <= j:
                        continue
                    cijk = cij & adj[k]
                    for l in cijk:
                        if l <= k:
                            continue
                        P = [[cols[c][r] for c in (i, j, k, l)] for r in range(4)]
                        P_inv = mat_inv_mod(P, p)
                        if P_inv is not None:
                            P2 = [[(P[a][b] * P[a][b]) % p for b in range(4)] for a in range(4)]
                            for Om, Gset in ((Om1, G1), (Om2, G2)):
                                M1 = [[sum(Om[a][c] * P2[c][b] for c in range(4)) % p for b in range(4)] for a in range(4)]
                                M2 = [[sum(P_inv[a][c] * M1[c][b] for c in range(4)) % p for b in range(4)] for a in range(4)]
                                edges = tuple((b, a) for b in range(4) for a in range(4) if M2[a][b] != 0)
                                Gset.add(edges)
        assert len(G1) == 1 and len(G2) == 1 and G1 == G2 and len(next(iter(G1))) == 16
    print(f"[PASS] Exhaustive natural-basis graph family check for (A1, A2, A3) over F_p for p in {primes}")


def check_5d_B1_B2():
    # 1. Exhaustive natural-basis uniqueness of C2 over F_5
    p = 5
    cols = []
    for v in itertools.product(range(p), repeat=4):
        for x in v:
            if x != 0:
                if x == 1:
                    cols.append(v)
                break
    adj = {i: set() for i in range(len(cols))}
    for i in range(len(cols)):
        u = cols[i]
        for j in range(i + 1, len(cols)):
            v = cols[j]
            if (u[3] * v[3]) % p == 0 and (u[0] * v[0] + 2 * u[2] * v[2]) % p == 0 and (u[1] * v[1] + u[2] * v[2]) % p == 0:
                adj[i].add(j)
                adj[j].add(i)
    nb_count = 0
    for i in range(len(cols)):
        for j in adj[i]:
            if j <= i:
                continue
            cij = adj[i] & adj[j]
            for k in cij:
                if k <= j:
                    continue
                cijk = cij & adj[k]
                for l in cijk:
                    if l <= k:
                        continue
                    P = [[cols[c][r] for c in (i, j, k, l)] for r in range(4)]
                    if mat_det_mod(P, p) != 0:
                        nb_count += 1
    assert nb_count == 1

    # 2. Verify all 5 explicit shift bases for B1 and B2 over Q
    F = Fraction
    OmB1_top = [
        [F(1), F(1), F(1), F(1)],
        [F(1), F(-1), F(1), F(1)],
        [F(1), F(1), F(-1), F(1)],
        [F(1), F(1), F(1), F(-1)],
    ]
    OmB2_top = [
        [F(1), F(1), F(3), F(1)],
        [F(1), F(-1), F(1), F(1)],
        [F(1), F(1), F(3), F(-1)],
        [F(1), F(1), F(3), F(1)],
    ]
    shifts_B1 = [
        (0, [0, 0, 0, 0]),
        (1, [-1, 1, 1, 1]),
        (2, [0, 0, 1, 1]),
        (3, [0, 1, 1, 2]),
        (4, [1, 0, 0, 0]),
    ]
    shifts_B2 = [
        (0, [0, 0, 0, 0]),
        (1, [0, 0, 1, -1]),
        (2, [1, 1, 0, -2]),
        (3, [1, 0, 1, 0]),
        (4, [1, 0, 0, 0]),
    ]
    for name, Om, shifts in (("B1", OmB1_top, shifts_B1), ("B2", OmB2_top, shifts_B2)):
        for k, mu in shifts:
            row4 = [-sum(F(mu[r]) * Om[r][j] for r in range(4)) for j in range(4)]
            wt = sum(1 for x in row4 if x != 0)
            assert wt == k, f"{name} shift for k={k} gave weight {wt}: {row4}"
    print("[PASS] 5D (B1, B2) unique-basis and 5-graph family checks")


def audit_files():
    # Dynamically assemble banned token list so this script contains zero banned literals.
    banned_all = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
        "assumed_" + "core_step",
    ]
    banned_lean_only = [
        "macro" + "_rules",
        "un" + "safe",
        "opa" + "que",
    ]
    targets = [
        HERE / "Question17RadicalsDetectability.lean",
        HERE / "README.md",
        HERE / "REPORT.md",
        HERE / "verify_all.py",
    ]
    for path in targets:
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_all:
            assert tok.lower() not in low, f"Banned token {tok!r} found in {path.name}"
        if path.suffix == ".lean":
            for tok in banned_lean_only:
                assert tok not in text, f"Banned Lean token {tok!r} found in {path.name}"
            for line in text.splitlines():
                s = line.strip()
                assert not s.startswith("import "), f"External import found in {path.name}: {s}"
                assert not s.startswith("axiom "), f"Custom axiom found in {path.name}: {s}"
                assert not s.startswith("macro "), f"Macro found in {path.name}: {s}"
                assert not s.startswith("elab "), f"Elab found in {path.name}: {s}"
    print("[PASS] Static hygiene & banned-token audit")


def find_lean():
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    home = Path.home()
    for cand in [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]:
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate lean binary (set LEAN_BIN or install Lean 4 v4.36.0)")


def check_lean():
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE.name)],
        cwd=HERE,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean exited with code {proc.returncode}")
    out = (proc.stdout + proc.stderr).strip()
    expected = "'EvoQ17.question17_complete_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert expected in out, f"Unexpected Lean axiom output:\n{out}"
    print(f"[PASS] Lean 4 verification succeeded: {expected}")


def main():
    check_4d_exact_Q()
    check_4d_exhaustive_Fp()
    check_5d_B1_B2()
    audit_files()
    check_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
