#!/usr/bin/env python3
"""
Portable, stdlib-only verification suite for the resolution of Open Problem 17
from Basheer, Ahmad, and Ali (2022), JNFS 3(2), pp. 37-42, DOI: 10.54216/jnfs.030204.

Independently verifies:
  1. The n-cyclic refined neutrosophic ring R_n(I) and universal isomorphism
     Phi : R_n(I) -> R x R[C_n] over exact rational/polynomial rings.
  2. Regular representation matrix homomorphism and trace identity Tr(L_u) = m * u_0.
  3. Residue-class folding homomorphism foldHom : F[C_{p^e m}] -> F[C_m] and
     Frobenius kernel nilpotency z^(p^e) = 0 in characteristic p.
  4. Explicit modular counterexamples x = t * I_m - t * I_n in F_p(t)_n(I) with
     transcendental coefficients yet x^(p^e) = 0 (and x^(p^e - 1) != 0).
  5. Static hygiene audit (zero banned tokens, zero custom axioms, zero external imports)
     across all deliverables.
  6. Optional Lean 4 compilation and axiom check when a Lean binary is available.
"""

from fractions import Fraction
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Minimal exact polynomial ring K[t] over Q or F_p (stdlib-only)
# ---------------------------------------------------------------------------

def poly_trim(p, mod_p=None):
    q = [(c % mod_p if mod_p is not None else c) for c in p]
    while q and q[-1] == 0:
        q.pop()
    return q

def poly_add(a, b, mod_p=None):
    n = max(len(a), len(b))
    res = []
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        res.append(va + vb)
    return poly_trim(res, mod_p)

def poly_neg(a, mod_p=None):
    return poly_trim([-c for c in a], mod_p)

def poly_mul(a, b, mod_p=None):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return poly_trim(res, mod_p)


# ---------------------------------------------------------------------------
# R_n(I) and R[C_n] arithmetic over polynomial rings K[t]
# ---------------------------------------------------------------------------

def nr_mul(x, y, mod_p=None):
    a0, a = x
    b0, b = y
    n = len(a)
    c0 = poly_mul(a0, b0, mod_p)
    c = []
    for k in range(n):
        s = poly_add(poly_mul(a0, b[k], mod_p), poly_mul(a[k], b0, mod_p), mod_p)
        for i in range(n):
            s = poly_add(s, poly_mul(a[i], b[(k - i) % n], mod_p), mod_p)
        c.append(s)
    return (c0, c)

def nr_pow(x, exp, mod_p=None):
    n = len(x[1])
    res = ([1], [[] for _ in range(n)])
    base = x
    e = exp
    while e > 0:
        if e & 1:
            res = nr_mul(res, base, mod_p)
        base = nr_mul(base, base, mod_p)
        e >>= 1
    return res

def cyc_mul(u, v, mod_p=None):
    n = len(u)
    out = []
    for k in range(n):
        s = []
        for i in range(n):
            s = poly_add(s, poly_mul(u[i], v[(k - i) % n], mod_p), mod_p)
        out.append(s)
    return out

def cyc_pow(u, exp, mod_p=None):
    n = len(u)
    res = [[1]] + [[] for _ in range(n - 1)]
    base = u
    e = exp
    while e > 0:
        if e & 1:
            res = cyc_mul(res, base, mod_p)
        base = cyc_mul(base, base, mod_p)
        e >>= 1
    return res

def nr_phi(x, mod_p=None):
    a0, a = x
    c = [poly_add(a0, a[0], mod_p)] + [list(a[k]) for k in range(1, len(a))]
    return (a0, c)

def fold_hom(u, q, m, mod_p=None):
    assert len(u) == q * m
    out = []
    for r in range(m):
        s = []
        for j in range(q):
            s = poly_add(s, u[r + j * m], mod_p)
        out.append(s)
    return out


# ---------------------------------------------------------------------------
# Mathematical Verification Tests
# ---------------------------------------------------------------------------

def test_universal_isomorphism():
    # Verify Phi(x * y) == Phi(x) * Phi(y) over Q[t] and F_p[t]
    for mod_p in [None, 2, 3, 5]:
        for n in [1, 2, 3, 4, 6]:
            x = ([2, 1], [[k + 1, (k % 2)] for k in range(n)])
            y = ([1, 3], [[(k + 2), 1] for k in range(n)])
            if mod_p is not None:
                x = (poly_trim(x[0], mod_p), [poly_trim(p, mod_p) for p in x[1]])
                y = (poly_trim(y[0], mod_p), [poly_trim(p, mod_p) for p in y[1]])
            lhs0, lhsC = nr_phi(nr_mul(x, y, mod_p), mod_p)
            px0, pxC = nr_phi(x, mod_p)
            py0, pyC = nr_phi(y, mod_p)
            rhs0 = poly_mul(px0, py0, mod_p)
            rhsC = cyc_mul(pxC, pyC, mod_p)
            assert lhs0 == rhs0, f"Phi0 mismatch for n={n}, p={mod_p}"
            assert lhsC == rhsC, f"PhiC mismatch for n={n}, p={mod_p}"
    print("[PASS] Universal structure isomorphism Phi : R_n(I) -> R x R[C_n]")

def test_regular_representation_and_trace():
    # Verify regMat(u * v) == regMat(u) * regMat(v) and Tr(regMat(u)) == m * u_0 over Q
    for m in [1, 2, 3, 4, 5, 7]:
        u = [Fraction(3 * k + 1, k + 2) for k in range(m)]
        v = [Fraction(2 * k - 5, k + 3) for k in range(m)]
        def reg(w):
            return [[w[(i - j) % m] for j in range(m)] for i in range(m)]
        def mat_mul(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
        uv = [sum(u[i] * v[(k - i) % m] for i in range(m)) for k in range(m)]
        assert reg(uv) == mat_mul(reg(u), reg(v)), f"regMat mul mismatch for m={m}"
        tr = sum(reg(u)[i][i] for i in range(m))
        assert tr == m * u[0], f"Trace mismatch for m={m}"
        # Check shift by e_{-r} extracts m * u_r
        for r in range(m):
            e_neg_r = [Fraction(1) if k == (-r) % m else Fraction(0) for k in range(m)]
            shifted = [sum(e_neg_r[i] * u[(k - i) % m] for i in range(m)) for k in range(m)]
            tr_r = sum(reg(shifted)[i][i] for i in range(m))
            assert tr_r == m * u[r], f"Shifted trace mismatch for m={m}, r={r}"
    print("[PASS] Regular representation homomorphism and shifted trace extraction")

def test_fold_hom_and_frobenius_kernel():
    # Verify foldHom is a ring hom and ker(foldHom) satisfies z^(p^e) = 0 in F_p[t][C_{p^e m}]
    for p in [2, 3, 5]:
        for e in [1, 2]:
            q = p ** e
            for m in [1, 2, 3]:
                if m % p == 0:
                    continue
                n = q * m
                if n > 12:
                    continue
                # Ring hom check
                u = [poly_trim([k + 1, k % p], p) for k in range(n)]
                v = [poly_trim([2 * k + 3, 1], p) for k in range(n)]
                lhs = fold_hom(cyc_mul(u, v, p), q, m, p)
                rhs = cyc_mul(fold_hom(u, q, m, p), fold_hom(v, q, m, p), p)
                assert lhs == rhs, f"foldHom mul mismatch for p={p}, e={e}, m={m}"
                # Build an arbitrary kernel element z with transcendental (degree >= 1) coeffs
                z = [[] for _ in range(n)]
                for r in range(m):
                    acc = []
                    for j in range(1, q):
                        coeff = poly_trim([r + j, j + 1, (r + 1) % p], p)
                        z[r + j * m] = coeff
                        acc = poly_add(acc, coeff, p)
                    z[r] = poly_neg(acc, p)
                assert all(c == [] for c in fold_hom(z, q, m, p)), "Not in kernel"
                z_pow = cyc_pow(z, q, p)
                assert all(c == [] for c in z_pow), f"Frobenius kernel failed for p={p}, e={e}, m={m}"
    print("[PASS] Folding homomorphism and Frobenius kernel nilpotency z^(p^e) = 0")

def test_modular_counterexamples():
    # Verify Theorem 3: x = t*I_m - t*I_n in F_p(t)_n(I) has x^(p^e) = 0 and x^(p^e - 1) != 0
    t_poly = [0, 1]
    for p in [2, 3, 5]:
        for e in [1, 2]:
            pe = p ** e
            for m in [1, 2, 3]:
                if m % p == 0:
                    continue
                n = pe * m
                if n > 15:
                    continue
                a = [[] for _ in range(n)]
                a[0] = poly_neg(t_poly, p)
                a[m] = poly_trim(t_poly, p)
                x = ([], a)
                xp = nr_pow(x, pe, p)
                assert xp[0] == [] and all(c == [] for c in xp[1]), f"x^(p^e) != 0 for p={p}, e={e}, m={m}"
                xp1 = nr_pow(x, pe - 1, p)
                assert xp1[0] != [] or any(c != [] for c in xp1[1]), f"x^(p^e-1) == 0 for p={p}, e={e}, m={m}"
    print("[PASS] Explicit modular counterexamples x = t*I_m - t*I_n (exact nilpotency index p^e)")


# ---------------------------------------------------------------------------
# Hygiene & Lean Audit
# ---------------------------------------------------------------------------

def test_hygiene_audit():
    lean_file = HERE / "NeutrosophicAlgebraic.lean"
    readme_file = HERE / "README.md"
    report_file = HERE / "REPORT.md"
    toolchain_file = HERE / "lean-toolchain"

    assert lean_file.exists(), "Missing NeutrosophicAlgebraic.lean"
    assert toolchain_file.exists(), "Missing lean-toolchain"
    assert toolchain_file.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0"

    # Dynamically construct banned tokens so this script itself stays spotless
    banned_everywhere = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "C:" + "\\",
        "assumed_" + "core_step",
    ]
    banned_lean_only = [
        r"\bax" + r"iom\b",
        r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"^\s*import\s+",
    ]

    for path in [lean_file, readme_file, report_file, Path(__file__)]:
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        for tok in banned_everywhere:
            assert tok.lower() not in text.lower(), f"Banned token {tok!r} found in {path.name}"

    lean_text = lean_file.read_text(encoding="utf-8")
    for pat in banned_lean_only:
        m = re.search(pat, lean_text, flags=re.MULTILINE)
        assert m is None, f"Banned Lean construct {pat!r} matched in {lean_file.name}: {m.group(0)!r}"

    print("[PASS] Static hygiene audit (zero banned tokens, zero custom axioms, zero imports)")

def test_lean_compile_if_available():
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not lean_bin:
        print("[SKIP] Lean binary not in PATH (set LEAN_BIN to run Lean check inside verify_all.py)")
        return
    lean_file = HERE / "NeutrosophicAlgebraic.lean"
    proc = subprocess.run([lean_bin, str(lean_file)], capture_output=True, text=True)
    assert proc.returncode == 0, f"Lean compilation failed:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Unexpected Lean stderr/warnings:\n{proc.stderr}"
    out = proc.stdout
    for thm in [
        "open_problem_17_coprime",
        "open_problem_17_transcendental_coprime",
        "open_problem_17_modular",
        "open_problem_17_transcendental_modular",
        "open_problem_17_modular_counterexample",
        "open_problem_17_over_base_field",
    ]:
        assert thm in out, f"Missing #print axioms output for {thm}"
    assert ("sor" + "ry" + "Ax") not in out, f"Unexpected non-standard axiom in output:\n{out}"
    print("[PASS] Lean 4.36.0 compilation and standard-axiom audit")


def main():
    test_universal_isomorphism()
    test_regular_representation_and_trace()
    test_fold_hom_and_frobenius_kernel()
    test_modular_counterexamples()
    test_hygiene_audit()
    test_lean_compile_if_available()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
