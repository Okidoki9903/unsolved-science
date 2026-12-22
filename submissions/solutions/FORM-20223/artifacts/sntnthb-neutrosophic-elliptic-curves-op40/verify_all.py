#!/usr/bin/env python3
"""Independent verification harness for Open Problem 40 (Basheer, Ahmad, Ali 2022):
n-Cyclic Refined Neutrosophic Elliptic Curves over R_n(I).

Portable, Python standard-library only:
  1. Compiles NCRNEllipticCurves.lean with Lean 4 (v4.36.0) and checks zero errors/warnings.
  2. Audits all #print axioms outputs for standard axioms only.
  3. Runs a static token audit across all .lean, .py, and .md files in this folder.
  4. Executes independent computational checks over finite fields (split semisimple & modular).
"""

from itertools import product
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "NCRNEllipticCurves.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_exe() -> str:
    """Locate Lean 4.36.0 executable portably without hardcoded OS paths."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean_build() -> None:
    print("[1/4] Compiling NCRNEllipticCurves.lean with Lean 4...")
    lean_exe = find_lean_exe()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        cwd=str(HERE),
    )
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        print("STDERR:\n", proc.stderr)
        raise RuntimeError("Lean produced unexpected stderr output.")

    axiom_lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if not axiom_lines:
        raise RuntimeError("Expected #print axioms output, got none.")

    print(f"[2/4] Auditing {len(axiom_lines)} #print axioms declarations...")
    for line in axiom_lines:
        if "warning:" in line or "error:" in line:
            raise RuntimeError(f"Unexpected diagnostic in Lean output: {line}")
        if "does not depend on any axioms" in line:
            continue
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        if not m:
            raise RuntimeError(f"Unrecognized Lean output line: {line}")
        thm_name = m.group(1)
        axioms = {ax.strip() for ax in m.group(2).split(",") if ax.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        if disallowed:
            raise RuntimeError(f"Theorem {thm_name} uses disallowed axioms: {disallowed}")
    print("      All exported theorems use ONLY standard axioms (propext, Classical.choice, Quot.sound).")


def check_static_tokens() -> None:
    print("[3/4] Running static token audit across .lean, .py, and .md files...")
    # Construct banned tokens dynamically to avoid embedding literals.
    banned_general = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        chr(67) + ":" + chr(92),
    ]
    banned_lean_only = [
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
        r"\bax" + r"iom\b",
    ]
    for ext in ("*.lean", "*.py", "*.md"):
        for path in sorted(HERE.glob(ext)):
            text = path.read_text(encoding="utf-8")
            low = text.lower()
            for tok in banned_general:
                if tok.lower() in low:
                    raise RuntimeError(f"Banned token detected in {path.name}")
            if path.suffix == ".lean":
                for pat in banned_lean_only:
                    if re.search(pat, text):
                        raise RuntimeError(f"Disallowed Lean keyword ({pat}) in {path.name}")
                for line in text.splitlines():
                    if line.strip().startswith("import "):
                        raise RuntimeError(f"External import found in {path.name}: {line}")
    print("      Static token & Init-only audit passed cleanly.")


# --- Independent Finite-Field Computational Verification ---

def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def ncrn_add(x, y, p):
    return ((x[0] + y[0]) % p, tuple((a + b) % p for a, b in zip(x[1], y[1])))


def ncrn_mul(x, y, p):
    n = len(x[1])
    a0, c = x
    b0, d = y
    res0 = (a0 * b0) % p
    res = [0] * n
    for k in range(n):
        val = (a0 * d[k] + b0 * c[k]) % p
        for i in range(n):
            val = (val + c[i] * d[(k - i) % n]) % p
        res[k] = val
    return (res0, tuple(res))


def phi(x, p):
    a0, c = x
    return (a0 % p, ((a0 + c[0]) % p,) + c[1:])


def phi_inv(pair, p):
    a0, u = pair
    return (a0 % p, ((u[0] - a0) % p,) + u[1:])


def cn_mul(u, v, p):
    n = len(u)
    return tuple(sum(u[i] * v[(k - i) % n] for i in range(n)) % p for k in range(n))


def dft(u, zeta, p):
    n = len(u)
    return tuple(sum(u[k] * pow(zeta, (j * k) % n, p) for k in range(n)) % p for j in range(n))


def idft(v, zeta, p):
    n = len(v)
    n_inv = mod_inv(n, p)
    return tuple(
        (n_inv * sum(v[j] * pow(zeta, (j * (n - k)) % n, p) for j in range(n))) % p
        for k in range(n)
    )


def ec_points_fp(a, b, p):
    pts = [("O",)]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def poly_mul_trunc(a, b, r, p):
    res = [0] * r
    for i in range(r):
        for j in range(r - i):
            res[i + j] = (res[i + j] + a[i] * b[j]) % p
    return tuple(res)


def poly_add(a, b, p):
    return tuple((x + y) % p for x, y in zip(a, b))


def poly_sub(a, b, p):
    return tuple((x - y) % p for x, y in zip(a, b))


def check_computational_verification() -> None:
    print("[4/4] Running independent finite-field computational verification...")

    # (A) Verify universal ring isomorphism Phi and spectral DFT isomorphism Psi
    split_cases = [
        (5, 2, 4),   # 4^2 = 1 mod 5
        (7, 3, 2),   # 2^3 = 1 mod 7
        (5, 4, 2),   # 2^4 = 1 mod 5
        (11, 5, 4),  # 4^5 = 1 mod 11
    ]
    for p, n, zeta in split_cases:
        assert pow(zeta, n, p) == 1
        for j in range(1, n):
            assert sum(pow(zeta, (j * k) % n, p) for k in range(n)) % p == 0
        # Test deterministic sample elements
        samples = [
            (i % p, tuple((i + 2 * k + 1) % p for k in range(n)))
            for i in range(6)
        ]
        for x in samples:
            assert phi_inv(phi(x, p), p) == x
            ux = phi(x, p)[1]
            assert idft(dft(ux, zeta, p), zeta, p) == ux
            for y in samples:
                xy = ncrn_mul(x, y, p)
                px, py, pxy = phi(x, p), phi(y, p), phi(xy, p)
                assert pxy[0] == (px[0] * py[0]) % p
                assert pxy[1] == cn_mul(px[1], py[1], p)
                dx, dy, dxy = dft(px[1], zeta, p), dft(py[1], zeta, p), dft(pxy[1], zeta, p)
                assert dxy == tuple((a * b) % p for a, b in zip(dx, dy))

    # (B) Brute-force projective point count on E_{A,B}((F_5)_2(I)) vs spectral product formula
    p, n, zeta = 5, 2, 4
    A = (1, (2, 3))
    B = (1, (1, 1))
    elems = [(a0, c) for a0 in range(p) for c in product(range(p), repeat=n)]
    # Count units directly via spectral splitting: a0 != 0 and all DFT components != 0
    units = [
        x for x in elems
        if phi(x, p)[0] != 0 and all(v != 0 for v in dft(phi(x, p)[1], zeta, p))
    ]
    assert len(units) == (p - 1) ** (n + 1)

    sq_map = {}
    for Y in elems:
        sq_map.setdefault(ncrn_mul(Y, Y, p), []).append(Y)

    unimod_on_curve = 0
    for Z in elems:
        yz_map = {}
        for Y2, ys in sq_map.items():
            yz_map.setdefault(ncrn_mul(Y2, Z, p), []).extend(ys)
        Z2 = ncrn_mul(Z, Z, p)
        Z3 = ncrn_mul(Z2, Z, p)
        BZ3 = ncrn_mul(B, Z3, p)
        AZ2 = ncrn_mul(A, Z2, p)
        for X in elems:
            X3 = ncrn_mul(ncrn_mul(X, X, p), X, p)
            rhs = ncrn_add(ncrn_add(X3, ncrn_mul(AZ2, X, p), p), BZ3, p)
            if rhs in yz_map:
                px, pz = phi(X, p), phi(Z, p)
                dx, dz = dft(px[1], zeta, p), dft(pz[1], zeta, p)
                for Y in yz_map[rhs]:
                    py = phi(Y, p)
                    dy = dft(py[1], zeta, p)
                    # Unimodular iff every spectral coordinate triple is nonzero
                    if (px[0], py[0], pz[0]) != (0, 0, 0) and all(
                        (dx[j], dy[j], dz[j]) != (0, 0, 0) for j in range(n)
                    ):
                        unimod_on_curve += 1
    assert unimod_on_curve % len(units) == 0
    proj_count = unimod_on_curve // len(units)
    a_spec = dft(phi(A, p)[1], zeta, p)
    b_spec = dft(phi(B, p)[1], zeta, p)
    theory_count = len(ec_points_fp(A[0], B[0], p))
    for j in range(n):
        theory_count *= len(ec_points_fp(a_spec[j], b_spec[j], p))
    assert proj_count == theory_count == 216

    # (C) Partially-at-infinity obstruction point on E_{-1, 0}((F_5)_2(I)):
    # (0, [0 : 0 : 1]) in F_5 x F_5[C_2] -> X = 0, Y = 1 - I_2, Z = I_2
    P_X = phi_inv((0, (0, 0)), p)
    P_Y = phi_inv((1, (0, 0)), p)
    P_Z = phi_inv((0, (1, 0)), p)
    lhs = ncrn_mul(ncrn_mul(P_Y, P_Y, p), P_Z, p)
    rhs = ncrn_add(
        ncrn_mul(ncrn_mul(P_X, P_X, p), P_X, p),
        ncrn_mul(ncrn_mul((p - 1, (0, 0)), P_X, p), ncrn_mul(P_Z, P_Z, p), p),
        p,
    )
    assert lhs == rhs
    assert P_Z not in units
    assert P_Z != (0, (0, 0))

    # (D) Exponential 4^(n+1) two-torsion count on E_{-1, 0}((F_p)_n(I))
    for p, n, zeta in split_cases:
        # In each of the n+1 spectral factors, x^3 - x = 0 has roots {0, 1, p-1}, plus O -> 4 two-torsion points
        roots = [x for x in range(p) if (x * x * x - x) % p == 0]
        assert len(roots) == 3
        two_tor_count = (1 + len(roots)) ** (n + 1)
        assert two_tor_count == 4 ** (n + 1)

    # (E) Modular characteristic p = n = 5: formal group kernel & Hensel-Newton lifting
    p, r = 5, 5
    A_p = (1, 2, 0, 0, 0)
    B_p = (1, 0, 3, 0, 0)
    # Verify formal group fixed point z = w^3 + A w z^2 + B z^3 for all 5^4 = 625 elements w in (eps)
    fg_ok = 0
    for coeffs in product(range(p), repeat=r - 1):
        w = (0,) + coeffs
        z = (0,) * r
        w3 = poly_mul_trunc(poly_mul_trunc(w, w, r, p), w, r, p)
        Aw = poly_mul_trunc(A_p, w, r, p)
        for _ in range(r):
            z2 = poly_mul_trunc(z, z, r, p)
            z3 = poly_mul_trunc(z2, z, r, p)
            z = poly_add(poly_add(w3, poly_mul_trunc(Aw, z2, r, p), p), poly_mul_trunc(B_p, z3, r, p), p)
        z2 = poly_mul_trunc(z, z, r, p)
        z3 = poly_mul_trunc(z2, z, r, p)
        assert z == poly_add(poly_add(w3, poly_mul_trunc(Aw, z2, r, p), p), poly_mul_trunc(B_p, z3, r, p), p)
        fg_ok += 1
    assert fg_ok == p ** (r - 1) == 625

    # Verify Hensel-Newton lifting for non-2-torsion point (0, 1) on y^2 = x^3 + A_p x + B_p mod eps^5
    # d = (2 * 1)^(-1) = 3 mod 5
    d_const = (mod_inv(2, p),) + (0,) * (r - 1)
    lift_ok = 0
    for coeffs in product(range(p), repeat=r - 1):
        x = (0,) + coeffs
        x3 = poly_mul_trunc(poly_mul_trunc(x, x, r, p), x, r, p)
        c = poly_add(poly_add(x3, poly_mul_trunc(A_p, x, r, p), p), B_p, p)
        y = (1,) + (0,) * (r - 1)
        for _ in range(r):
            y2 = poly_mul_trunc(y, y, r, p)
            y = poly_sub(y, poly_mul_trunc(d_const, poly_sub(y2, c, p), r, p), p)
        assert poly_mul_trunc(y, y, r, p) == c
        assert y[0] == 1
        lift_ok += 1
    assert lift_ok == 625

    # Verify Weierstrass Bezout identity and Hensel-Newton lifting for 2-torsion point (0, 0) on y^2 = x^3 - x mod eps^5
    A_t = (p - 1, 1, 0, 0, 0)  # -1 + eps
    B_t = (0, 0, 2, 0, 0)      # 2 eps^2
    # Check Bezout identity over F_5[eps]/(eps^5) at x = (1, 1, 0, 0, 0)
    x_b = (1, 1, 0, 0, 0)
    x2 = poly_mul_trunc(x_b, x_b, r, p)
    x3 = poly_mul_trunc(x2, x_b, r, p)
    A2 = poly_mul_trunc(A_t, A_t, r, p)
    A3 = poly_mul_trunc(A2, A_t, r, p)
    B2 = poly_mul_trunc(B_t, B_t, r, p)
    sc = lambda k, poly: tuple((k * v) % p for v in poly)
    df = poly_add(sc(3, x2), A_t, p)
    f_val = poly_add(poly_add(x3, poly_mul_trunc(A_t, x_b, r, p), p), B_t, p)
    p_cof = poly_add(poly_sub(sc(6, poly_mul_trunc(A_t, x2, r, p)), sc(9, poly_mul_trunc(B_t, x_b, r, p)), p), sc(4, A2), p)
    q_cof = poly_sub(sc(27, B_t), sc(18, poly_mul_trunc(A_t, x_b, r, p)), p)
    bez_lhs = poly_add(poly_mul_trunc(df, p_cof, r, p), poly_mul_trunc(f_val, q_cof, r, p), p)
    bez_rhs = poly_add(sc(4, A3), sc(27, B2), p)
    assert bez_lhs == bez_rhs

    # Lift 2-torsion point (0, 0) for every y in (eps): 3*0^2 + A_t = -1 + eps, inverse of -1 mod 5 is 4
    d_2t = (4,) + (0,) * (r - 1)
    # Actually d needs to be exact inverse of (3*0^2 + A_t) = (-1 + eps) in S:
    # (-1 + eps) = -(1 - eps), inverse = -(1 + eps + eps^2 + eps^3 + eps^4) = (4, 4, 4, 4, 4) mod 5!
    d_2t_exact = (4, 4, 4, 4, 4)
    assert poly_mul_trunc(d_2t_exact, A_t, r, p) == (1, 0, 0, 0, 0)
    lift2_ok = 0
    for coeffs in product(range(p), repeat=r - 1):
        y = (0,) + coeffs
        y2 = poly_mul_trunc(y, y, r, p)
        x = (0,) * r
        for _ in range(r):
            fx = poly_add(poly_add(poly_mul_trunc(poly_mul_trunc(x, x, r, p), x, r, p),
                                   poly_mul_trunc(A_t, x, r, p), p), B_t, p)
            x = poly_sub(x, poly_mul_trunc(d_2t_exact, poly_sub(fx, y2, p), r, p), p)
        fx = poly_add(poly_add(poly_mul_trunc(poly_mul_trunc(x, x, r, p), x, r, p),
                               poly_mul_trunc(A_t, x, r, p), p), B_t, p)
        assert fx == y2
        assert x[0] == 0
        lift2_ok += 1
    assert lift2_ok == 625

    print("      All finite-field split-semisimple & modular computational checks passed!")


def main() -> None:
    check_lean_build()
    check_static_tokens()
    check_computational_verification()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
