#!/usr/bin/env python3
"""
Portable stdlib-only verification harness for the resolution of
Question 24 (q:autotopy) of arXiv:2610.22248 (FORM-20857).
"""

import itertools
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "AutotopyGroupScheme.lean"
TOOLCHAIN_FILE = HERE / "lean-toolchain"


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    tc_dir = tc.replace("/", "--").replace(":", "---")
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / tc_dir / "bin" / name
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def audit_hygiene() -> None:
    # Construct audit tokens dynamically so no banned literal appears in this script.
    banned_anywhere = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + chr(92),
    ]
    banned_lean_only = [
        r"\bimport\b",
        r"\baxiom\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
    ]
    files = [p for p in HERE.iterdir() if p.is_file() and p.suffix in {".lean", ".py", ".md"}]
    for fpath in files:
        text = fpath.read_text(encoding="utf-8")
        for tok in banned_anywhere:
            if tok.lower() in text.lower():
                raise AssertionError(f"Hygiene failure: forbidden token in {fpath.name}")
        if fpath.suffix == ".lean":
            for pat in banned_lean_only:
                if re.search(pat, text):
                    raise AssertionError(f"Lean hygiene failure ({pat}) in {fpath.name}")
    print("[PASS] Hygiene audit: zero banned tokens, zero external imports, zero custom axioms.")


def check_lean() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    combined = proc.stdout + "\n" + proc.stderr
    if "warning:" in combined.lower() or "error:" in combined.lower():
        print(combined)
        raise AssertionError("Lean produced warnings or errors.")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    if len(axiom_lines) < 16:
        raise AssertionError(f"Expected >= 16 axiom audit lines, got {len(axiom_lines)}")
    for ln in axiom_lines:
        m = re.search(r"\[([^\]]*)\]", ln)
        if not m:
            raise AssertionError(f"Unexpected axiom line format: {ln}")
        used = {a.strip() for a in m.group(1).split(",") if a.strip()}
        if not used.issubset(allowed_axioms):
            raise AssertionError(f"Non-standard axioms detected: {used} in {ln}")
    print(f"[PASS] Lean 4 compilation succeeded (0 errors, 0 warnings, {len(axiom_lines)} theorems audited, standard axioms only).")


def mat_mul(A, B, mod):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % mod for j in range(n)] for i in range(n)]


def mat_hadamard(A, B, mod):
    n = len(A)
    return [[(A[i][j] * B[i][j]) % mod for j in range(n)] for i in range(n)]


def is_inv_2x2(A, mod):
    det = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % mod
    for d in range(mod):
        if (det * d) % mod == 1:
            return True, [
                [(A[1][1] * d) % mod, (-A[0][1] * d) % mod],
                [(-A[1][0] * d) % mod, (A[0][0] * d) % mod],
            ]
    return False, None


def verify_finite_rings() -> None:
    M = [[1, 1], [0, 1]]
    for mod in (2, 3, 4, 5, 6):
        Minv = [[1, (-1) % mod], [0, 1]]
        mats = []
        invs = {}
        for a, b, c, d in itertools.product(range(mod), repeat=4):
            A = [[a, b], [c, d]]
            ok, inv = is_inv_2x2(A, mod)
            if ok:
                mats.append(A)
                invs[(a, b, c, d)] = inv

        atp_elems = []
        satp_count = 0
        for X in mats:
            Xinv = invs[(X[0][0], X[0][1], X[1][0], X[1][1])]
            for Y in mats:
                if (X[0][0] * Y[0][1]) % mod != 0 or (X[0][1] * Y[0][0]) % mod != 0:
                    continue
                if (X[1][0] * Y[1][1]) % mod != 0 or (X[1][1] * Y[1][0]) % mod != 0:
                    continue
                Yinv = invs[(Y[0][0], Y[0][1], Y[1][0], Y[1][1])]
                P = [[(X[k][i] * Xinv[i][k]) % mod for i in range(2)] for k in range(2)]
                Q = [[(Y[k][i] * Yinv[i][k]) % mod for i in range(2)] for k in range(2)]
                assert P == Q
                a = [(X[k][0] + X[k][1]) % mod for k in range(2)]
                b = [(Y[k][0] + Y[k][1]) % mod for k in range(2)]
                Da = [[a[0], 0], [0, a[1]]]
                Db = [[b[0], 0], [0, b[1]]]
                assert mat_mul(Da, P, mod) == X
                assert mat_mul(Db, P, mod) == Y
                Z = mat_mul(mat_mul(M, mat_hadamard(X, Y, mod), mod), Minv, mod)
                okZ, _ = is_inv_2x2(Z, mod)
                assert okZ
                atp_elems.append((X, Y, Z))
                if X == Y:
                    satp_count += 1

        units = [u for u in range(mod) if any((u * v) % mod == 1 for v in range(mod))]
        idem_perms = 0
        for p00, p01, p10, p11 in itertools.product(range(mod), repeat=4):
            P = [[p00, p01], [p10, p11]]
            if all((P[k][i] ** 2) % mod == P[k][i] for k in range(2) for i in range(2)):
                if all((P[k][0] + P[k][1]) % mod == 1 and (P[k][0] * P[k][1]) % mod == 0 for k in range(2)):
                    if all((P[0][i] + P[1][i]) % mod == 1 and (P[0][i] * P[1][i]) % mod == 0 for i in range(2)):
                        idem_perms += 1
        assert len(atp_elems) == (len(units) ** 4) * idem_perms
        assert satp_count == (len(units) ** 2) * idem_perms

        # Check non-abelianity whenever |units| >= 2
        if len(units) >= 2:
            u = [x for x in units if x != 1][0]
            Da = [[u, 0], [0, 1]]
            Pswap = [[0, 1], [1, 0]]
            assert mat_mul(Pswap, Da, mod) != mat_mul(Da, Pswap, mod)

    print("[PASS] Exhaustive finite-ring verification over Z/2Z, Z/3Z, Z/4Z, Z/5Z, Z/6Z (including nilpotents and disconnected rings).")


def verify_dual_numbers_char2() -> None:
    # Dual numbers over F_2: elements (re, im) in F_2 x F_2 with (a,b)*(c,d) = (ac, ad+bc)
    def d_add(x, y):
        return ((x[0] ^ y[0]), (x[1] ^ y[1]))

    def d_mul(x, y):
        return ((x[0] & y[0]), ((x[0] & y[1]) ^ (x[1] & y[0])))

    elems = [(r, i) for r in (0, 1) for i in (0, 1)]
    ZERO = (0, 0)
    ONE = (1, 0)
    count_mod_I = 0
    for p00, p01, p10, p11 in itertools.product(elems, repeat=4):
        P = [[p00, p01], [p10, p11]]
        if not all(d_mul(P[k][i], P[k][i]) == P[k][i] for k in range(2) for i in range(2)):
            continue
        if not all(d_add(P[k][0], P[k][1]) == ONE and d_mul(P[k][0], P[k][1]) == ZERO for k in range(2)):
            continue
        if not all(d_add(P[0][i], P[1][i]) == ONE and d_mul(P[0][i], P[1][i]) == ZERO for i in range(2)):
            continue
        if P[0][0][0] == 1 and P[0][1][0] == 0 and P[1][0][0] == 0 and P[1][1][0] == 1:
            assert P == [[ONE, ZERO], [ZERO, ONE]]
            count_mod_I += 1
    assert count_mod_I == 1
    print("[PASS] Dual-number verification over F_2[eps]/(eps^2): Lie(S_2) = 0 even in char 2.")


def main() -> int:
    audit_hygiene()
    check_lean()
    verify_finite_rings()
    verify_dual_numbers_char2()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
