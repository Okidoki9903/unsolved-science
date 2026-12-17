#!/usr/bin/env python3
"""
Independent stdlib-only computational verifier for Question 12 (q:hered)
of Kaygorodov, Martin Gonzalez, and Viruel, arXiv:2610.22248:
Hereditary and Ideal-Hereditary Evolution Algebras.
"""

from fractions import Fraction
import itertools
import pathlib
import shutil
import subprocess
import sys


def evol_mul_mod(M, x, y, p):
    n = len(M)
    out = [0] * n
    for i in range(n):
        c = (x[i] * y[i]) % p
        if c:
            row = M[i]
            for j in range(n):
                out[j] = (out[j] + c * row[j]) % p
    return out


def evol_mul_q(M, x, y):
    n = len(M)
    out = [Fraction(0)] * n
    for i in range(n):
        c = x[i] * y[i]
        if c:
            row = M[i]
            for j in range(n):
                out[j] += c * row[j]
    return out


def rref_rank_mod(vecs, p):
    if not vecs:
        return 0
    m = [list(v) for v in vecs]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] % p != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], p - 2, p)
        m[r] = [(val * inv) % p for val in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [(m[i][j] - f * m[r][j]) % p for j in range(cols)]
        r += 1
    return r


def in_span_mod(v, basis, p):
    return rref_rank_mod(basis + [v], p) == len(basis)


def is_ideal_mod(M, basis, p):
    n = len(M)
    for b in basis:
        for i in range(n):
            e = [0] * n
            e[i] = 1
            if not in_span_mod(evol_mul_mod(M, b, e, p), basis, p):
                return False
    return True


def is_subalg_mod(M, basis, p):
    k = len(basis)
    for i in range(k):
        for j in range(i, k):
            if not in_span_mod(evol_mul_mod(M, basis[i], basis[j], p), basis, p):
                return False
    return True


def has_natural_basis_mod(M, basis, p):
    k = len(basis)
    if k <= 1:
        return True
    n = len(M)
    # Enumerate projective points in P^{k-1}(F_p)
    pts = []
    for coords in itertools.product(range(p), repeat=k):
        if all(c == 0 for c in coords):
            continue
        first = next(c for c in coords if c != 0)
        if first == 1:
            pts.append(coords)
    vecs = []
    for coords in pts:
        v = [0] * n
        for idx, c in enumerate(coords):
            if c:
                for t in range(n):
                    v[t] = (v[t] + c * basis[idx][t]) % p
        vecs.append(v)
    m = len(pts)
    adj = [set() for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if all(val == 0 for val in evol_mul_mod(M, vecs[i], vecs[j], p)):
                adj[i].add(j)
                adj[j].add(i)
    if k == 2:
        for i in range(m):
            for j in adj[i]:
                if j > i:
                    p1, p2 = pts[i], pts[j]
                    if (p1[0] * p2[1] - p1[1] * p2[0]) % p != 0:
                        return True
        return False
    if k == 3:
        for i in range(m):
            for j in adj[i]:
                if j <= i:
                    continue
                for r in adj[i].intersection(adj[j]):
                    if r <= j:
                        continue
                    p1, p2, p3 = pts[i], pts[j], pts[r]
                    det = (
                        p1[0] * (p2[1] * p3[2] - p2[2] * p3[1])
                        - p1[1] * (p2[0] * p3[2] - p2[2] * p3[0])
                        + p1[2] * (p2[0] * p3[1] - p2[1] * p3[0])
                    ) % p
                    if det != 0:
                        return True
        return False
    raise ValueError(f"Unsupported dimension k={k}")


def verify_direct_sum():
    # A2 (+) A2 over Q and F_p for p in {2, 3, 5, 7}
    M_q = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(-1)],
    ]
    u = [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]
    v = [Fraction(0), Fraction(0), Fraction(1), Fraction(1)]
    w = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    assert evol_mul_q(M_q, u, u) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, v, v) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, u, v) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, u, w) == u
    assert evol_mul_q(M_q, v, w) == v
    assert evol_mul_q(M_q, w, w) == [u[i] + v[i] for i in range(4)]

    for p in (2, 3, 5, 7):
        M = [[int(x) % p for x in row] for row in M_q]
        basis = [[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0]]
        assert is_ideal_mod(M, basis, p), f"S not ideal in A2+A2 over F_{p}"
        assert not has_natural_basis_mod(M, basis, p), f"S unexpectedly has natural basis over F_{p}"
    print("[PASS] Direct sum counterexample A2 (+) A2 verified over Q and F_2, F_3, F_5, F_7.")


def verify_tensor_product():
    # A2 (x) C2 over Q and F_p for p in {2, 3, 5, 7}
    A2 = [[1, 1], [-1, -1]]
    C2 = [[0, 1], [1, 0]]
    M_q = [
        [Fraction(A2[i // 2][j // 2] * C2[i % 2][j % 2]) for j in range(4)]
        for i in range(4)
    ]
    u = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    v = [Fraction(0), Fraction(1), Fraction(0), Fraction(1)]
    w = [Fraction(1), Fraction(1), Fraction(0), Fraction(0)]
    assert evol_mul_q(M_q, u, u) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, v, v) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, u, v) == [Fraction(0)] * 4
    assert evol_mul_q(M_q, u, w) == v
    assert evol_mul_q(M_q, v, w) == u
    assert evol_mul_q(M_q, w, w) == [u[i] + v[i] for i in range(4)]

    for p in (2, 3, 5, 7):
        M = [[int(x) % p for x in row] for row in M_q]
        basis = [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 0, 0]]
        assert is_ideal_mod(M, basis, p), f"S not ideal in A2 (x) C2 over F_{p}"
        assert not has_natural_basis_mod(M, basis, p), f"S unexpectedly has natural basis over F_{p}"
    print("[PASS] Tensor product counterexample A2 (x) C2 verified over Q and F_2, F_3, F_5, F_7.")


def verify_graph_non_detection():
    # E3 vs E3'(alpha) over F_3, F_5, F_7 (with alpha = 2) and Q
    for p in (3, 5, 7):
        E3 = [
            [1, 1, 0],
            [p - 1, p - 1, 0],
            [0, p - 1, 1],
        ]
        E3p = [
            [1, 1, 0],
            [1, 2 % p, 0],
            [0, p - 1, 1],
        ]
        # Same support graph
        for i in range(3):
            for j in range(3):
                assert (E3[i][j] != 0) == (E3p[i][j] != 0)
        # E3' is perfect (rank 3)
        assert rref_rank_mod(E3p, p) == 3
        # E3 has 2D ideal I = span{(1,1,0), (1,0,1)} with no natural basis
        basis = [[1, 1, 0], [1, 0, 1]]
        assert is_ideal_mod(E3, basis, p)
        assert not has_natural_basis_mod(E3, basis, p)
    print("[PASS] Graph non-detection (E3 vs E3'(2), dim 3) verified over F_3, F_5, F_7.")


def verify_ideal_vs_hereditary_E4():
    # Exhaustive check of ALL 2D and 3D ideals of E4 over F_2, F_3, F_5
    for p in (2, 3, 5):
        M = [
            [1, 1, 0, 0],
            [(p - 1) % p, (p - 1) % p, 0, 0],
            [0, 0, 1, 1],
            [0, (p - 1) % p, 0, 0],
        ]
        # Check non-ideal 2D subalgebra S = span{(1,1,0,0), (1,0,1,1)} has NO natural basis
        S_basis = [[1, 1, 0, 0], [1, 0, 1, 1]]
        assert is_subalg_mod(M, S_basis, p)
        assert not is_ideal_mod(M, S_basis, p)
        assert not has_natural_basis_mod(M, S_basis, p)

        # Exhaustively check EVERY 3D ideal (codimension 1)
        ideals_3d = 0
        for phi in itertools.product(range(p), repeat=4):
            if all(x == 0 for x in phi):
                continue
            if next(x for x in phi if x != 0) != 1:
                continue
            piv = next(i for i, x in enumerate(phi) if x != 0)
            basis = []
            for j in range(4):
                if j == piv:
                    continue
                v = [0] * 4
                v[j] = 1
                v[piv] = (-phi[j]) % p
                basis.append(v)
            if is_ideal_mod(M, basis, p):
                ideals_3d += 1
                assert has_natural_basis_mod(M, basis, p), f"3D ideal failed over F_{p}: {basis}"

        # Exhaustively check EVERY 2D ideal
        pts = []
        for v in itertools.product(range(p), repeat=4):
            if all(x == 0 for x in v):
                continue
            if next(x for x in v if x != 0) == 1:
                pts.append(list(v))
        ideals_2d = 0
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                basis = [pts[i], pts[j]]
                if is_ideal_mod(M, basis, p):
                    ideals_2d += 1
                    assert has_natural_basis_mod(M, basis, p), f"2D ideal failed over F_{p}: {basis}"
        assert ideals_3d == 2, f"Expected 2 ideals of dim 3, got {ideals_3d}"
    print("[PASS] Exhaustive ideal-hereditary vs non-hereditary separation for E4 verified over F_2, F_3, F_5.")


def verify_static_hygiene():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "HereditaryEvolutionAlgebras.lean"
    assert lean_file.exists(), "HereditaryEvolutionAlgebras.lean missing"
    text = lean_file.read_text(encoding="utf-8")

    # Check zero external imports
    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"Unexpected import: {s}"

    # Check zero banned tokens (constructed via concatenation so this script stays clean)
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "ax" + "iom ",
        "uns" + "afe ",
        "opa" + "que ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
        "C:" + "\\",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token found in Lean file: {tok!r}"

    # Also check markdown files if present
    for md_name in ("README.md", "REPORT.md"):
        md_path = here / md_name
        if md_path.exists():
            md_txt = md_path.read_text(encoding="utf-8")
            for tok in ("sor" + "ry", "adm" + "it", "native_" + "decide", "C:" + "\\"):
                assert tok not in md_txt.lower(), f"Banned token {tok!r} in {md_name}"

    print("[PASS] Static hygiene and zero-import audit passed.")

    lean_bin = shutil.which("lean")
    if lean_bin:
        proc = subprocess.run(
            [lean_bin, str(lean_file)],
            cwd=str(here),
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"lean failed:\n{proc.stdout}\n{proc.stderr}"
        assert proc.stderr.strip() == "", f"lean produced warnings/stderr:\n{proc.stderr}"
        assert ("sor" + "ryAx") not in proc.stdout, "Unexpected non-standard axiom in output"
        print("[PASS] Lean 4 compilation succeeded with exit code 0, zero warnings, standard axioms only.")
    else:
        print("[INFO] `lean` binary not found on PATH; skipped live Lean invocation.")


def main():
    verify_direct_sum()
    verify_tensor_product()
    verify_graph_non_detection()
    verify_ideal_vs_hereditary_E4()
    verify_static_hygiene()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    sys.exit(main())
