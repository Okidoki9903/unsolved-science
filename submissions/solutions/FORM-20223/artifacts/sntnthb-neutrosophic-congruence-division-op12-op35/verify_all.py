#!/usr/bin/env python3
"""
Standalone verification suite for FORM-20223 (Basheer-Ahmad-Ali 2022),
Open Problems 12 (linear congruences in Z_n(I)) and 35 (division in Z_n(I)).

Stdlib-only Python 3 script that performs:
  1. Static hygiene and zero-banned-token audit across all project files.
  2. Lean 4.36.0 compilation and strict axiom audit of Form20223CongruenceDivision.lean.
  3. Independent Python reference implementation and randomized + edge-case
     verification of ring isomorphism, unimodular diagonalization, exact division,
     canonical division with remainder, linear congruences, and simultaneous
     systems of linear congruences for n = 1, 2, 3, 4, 5, 6.
"""

from __future__ import annotations

import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import List, Optional, Tuple

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Form20223CongruenceDivision.lean"

EXPECTED_THEOREMS = [
    "Form20223.divideZNI_sound",
    "Form20223.divideZNI_complete",
    "Form20223.divideZNI_iff",
    "Form20223.divideZNI_all_quotients",
    "Form20223.nonZeroDivisor_iff",
    "Form20223.divRemZNI_eq",
    "Form20223.divRemZNI_bounds",
    "Form20223.divRemZNI_rem_zero_iff",
    "Form20223.divRemZNI_unique",
    "Form20223.solveLinCongZNI_sound",
    "Form20223.solveLinCongZNI_complete",
    "Form20223.solveLinCongZNI_iff",
    "Form20223.solveLinCongZNI_all_solutions",
    "Form20223.solveSystemLinCongZNI_sound",
    "Form20223.solveSystemLinCongZNI_complete",
    "Form20223.solveSystemLinCongZNI_iff",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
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
    raise RuntimeError("Could not locate Lean 4 executable.")


# ---------------------------------------------------------------------------
# 1. Static Hygiene Audit
# ---------------------------------------------------------------------------

def run_hygiene_audit() -> None:
    print("[1/3] Running static hygiene audit...")
    banned_tokens = [
        "sor" + "ry",
        "adm" + "it",
        "native" + "_decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    lean_forbidden_kw = [
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"^\s*ax" + r"iom\b",
        r"^\s*im" + r"port\b",
    ]

    files = [
        p for p in HERE.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"}
    ]
    assert LEAN_FILE in files, f"Missing {LEAN_FILE.name}"

    for path in sorted(files):
        text = path.read_text(encoding="utf-8")
        lower = text.lower()
        for tok in banned_tokens:
            if tok.lower() in lower:
                raise AssertionError(f"Banned token found in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for pat in lean_forbidden_kw:
                if re.search(pat, text, flags=re.MULTILINE):
                    raise AssertionError(f"Forbidden Lean construct {pat} in {path.name}")
    print(f"    Checked {len(files)} files: 0 banned tokens, 0 forbidden Lean constructs.")


# ---------------------------------------------------------------------------
# 2. Lean 4 Compilation & Axiom Audit
# ---------------------------------------------------------------------------

def run_lean_verification() -> None:
    print("[2/3] Compiling Lean 4 formalization and auditing axioms...")
    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected Lean stderr output:\n{proc.stderr}")

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    for ln in lines:
        if "warning:" in ln.lower() or "error:" in ln.lower():
            raise AssertionError(f"Lean emitted warning/error: {ln}")

    seen = {}
    pat = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    for ln in lines:
        m = pat.match(ln)
        if not m:
            raise AssertionError(f"Unexpected Lean stdout line: {ln}")
        thm_name = m.group(1)
        ax_str = m.group(2).strip()
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        if not axs.issubset(ALLOWED_AXIOMS):
            raise AssertionError(f"Disallowed axioms for {thm_name}: {axs - ALLOWED_AXIOMS}")
        seen[thm_name] = axs

    missing = [t for t in EXPECTED_THEOREMS if t not in seen]
    if missing:
        raise AssertionError(f"Missing #print axioms output for: {missing}")

    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(
        f"    Lean 4 compiled cleanly (0 errors, 0 warnings, {line_count} lines); "
        f"all {len(EXPECTED_THEOREMS)} headline theorems use only standard axioms."
    )


# ---------------------------------------------------------------------------
# 3. Independent Pure-Python Reference Implementation & Stress Tests
# ---------------------------------------------------------------------------

def ediv_emod(a: int, b: int) -> Tuple[int, int]:
    """Euclidean division matching Lean 4 Int.ediv / Int.emod (0 <= r < |b|)."""
    assert b != 0
    if b > 0:
        q, r = divmod(a, b)
        return q, r
    else:
        q, r = divmod(a, -b)
        return -q, r


def mat_id(n: int) -> List[List[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    r = len(A)
    k = len(B)
    c = len(B[0]) if k > 0 else 0
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def mat_vec(A: List[List[int]], v: List[int]) -> List[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def diag_decomp(A: List[List[int]]) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[List[int]], List[List[int]]]:
    """Constructive unimodular diagonalization U * A * V = D matching Lean's diagDecomp."""
    r = len(A)
    c = len(A[0]) if r > 0 else 0
    U = mat_id(r)
    Uinv = mat_id(r)
    V = mat_id(c)
    Vinv = mat_id(c)
    M = [row[:] for row in A]

    def row_swap(a: int, b: int) -> None:
        if a == b:
            return
        M[a], M[b] = M[b], M[a]
        U[a], U[b] = U[b], U[a]
        for i in range(r):
            Uinv[i][a], Uinv[i][b] = Uinv[i][b], Uinv[i][a]

    def col_swap(a: int, b: int) -> None:
        if a == b:
            return
        for i in range(r):
            M[i][a], M[i][b] = M[i][b], M[i][a]
        for i in range(c):
            V[i][a], V[i][b] = V[i][b], V[i][a]
        Vinv[a], Vinv[b] = Vinv[b], Vinv[a]

    def row_add(a: int, b: int, q: int) -> None:
        assert a != b
        if q == 0:
            return
        for j in range(c):
            M[a][j] += q * M[b][j]
        for j in range(r):
            U[a][j] += q * U[b][j]
        for i in range(r):
            Uinv[i][b] -= q * Uinv[i][a]

    def col_add(a: int, b: int, q: int) -> None:
        assert a != b
        if q == 0:
            return
        for i in range(r):
            M[i][b] += M[i][a] * q
        for i in range(c):
            V[i][b] += V[i][a] * q
        for j in range(c):
            Vinv[a][j] -= q * Vinv[b][j]

    for k in range(min(r, c)):
        found = None
        best_abs = None
        for i in range(k, r):
            for j in range(k, c):
                val = M[i][j]
                if val != 0:
                    av = abs(val)
                    if best_abs is None or av < best_abs:
                        best_abs = av
                        found = (i, j)
        if found is None:
            break
        row_swap(k, found[0])
        col_swap(k, found[1])

        while True:
            p = M[k][k]
            bad_i = None
            for i in range(k + 1, r):
                _, rem = ediv_emod(M[i][k], p)
                if rem != 0:
                    bad_i = i
                    break
            if bad_i is not None:
                q, _ = ediv_emod(M[bad_i][k], p)
                row_add(bad_i, k, -q)
                row_swap(bad_i, k)
                continue
            for i in range(k + 1, r):
                q, _ = ediv_emod(M[i][k], p)
                row_add(i, k, -q)
            bad_j = None
            for j in range(k + 1, c):
                _, rem = ediv_emod(M[k][j], p)
                if rem != 0:
                    bad_j = j
                    break
            if bad_j is not None:
                q, _ = ediv_emod(M[k][bad_j], p)
                col_add(k, bad_j, -q)
                col_swap(bad_j, k)
                continue
            for j in range(k + 1, c):
                q, _ = ediv_emod(M[k][j], p)
                col_add(k, j, -q)
            break

    assert mat_mul(U, Uinv) == mat_id(r)
    assert mat_mul(Uinv, U) == mat_id(r)
    assert mat_mul(V, Vinv) == mat_id(c)
    assert mat_mul(Vinv, V) == mat_id(c)
    assert mat_mul(mat_mul(U, A), V) == M
    for i in range(r):
        for j in range(c):
            if i != j:
                assert M[i][j] == 0
    return U, Uinv, V, Vinv, M


def solve_int_linear(A: List[List[int]], b: List[int]) -> Optional[List[int]]:
    r = len(A)
    c = len(A[0]) if r > 0 else 0
    U, _, V, _, D = diag_decomp(A)
    b_prime = mat_vec(U, b)
    w = [0] * c
    for i in range(r):
        if i < c:
            d = D[i][i]
            if d == 0:
                if b_prime[i] != 0:
                    return None
            else:
                q, rem = ediv_emod(b_prime[i], d)
                if rem != 0:
                    return None
                w[i] = q
        else:
            if b_prime[i] != 0:
                return None
    x = mat_vec(V, w)
    assert mat_vec(A, x) == b
    return x


class ZNI:
    """Element a0 + sum_{i=0}^{n-1} a[i] I_i of Z_n(I), where I_0 = I_n."""

    def __init__(self, scalar: int, indet: List[int]):
        self.scalar = scalar
        self.indet = list(indet)
        self.n = len(self.indet)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, ZNI) and self.scalar == other.scalar and self.indet == other.indet

    def __add__(self, other: ZNI) -> ZNI:
        return ZNI(self.scalar + other.scalar, [a + b for a, b in zip(self.indet, other.indet)])

    def __sub__(self, other: ZNI) -> ZNI:
        return ZNI(self.scalar - other.scalar, [a - b for a, b in zip(self.indet, other.indet)])

    def __mul__(self, other: ZNI) -> ZNI:
        n = self.n
        out = [0] * n
        for k in range(n):
            conv_k = sum(self.indet[(k - j) % n] * other.indet[j] for j in range(n))
            out[k] = self.scalar * other.indet[k] + other.scalar * self.indet[k] + conv_k
        return ZNI(self.scalar * other.scalar, out)

    def phi(self) -> Tuple[int, List[int]]:
        v = self.indet[:]
        v[0] += self.scalar
        return self.scalar, v

    @staticmethod
    def psi(scalar: int, vec: List[int]) -> ZNI:
        ind = vec[:]
        ind[0] -= scalar
        return ZNI(scalar, ind)

    @staticmethod
    def zero(n: int) -> ZNI:
        return ZNI(0, [0] * n)

    @staticmethod
    def one(n: int) -> ZNI:
        return ZNI(1, [0] * n)


def circ_mat(u: List[int]) -> List[List[int]]:
    n = len(u)
    return [[u[(i - j) % n] for j in range(n)] for i in range(n)]


def divide_zni(a: ZNI, b: ZNI) -> Optional[ZNI]:
    a0, av = a.phi()
    b0, bv = b.phi()
    if a0 == 0:
        if b0 != 0:
            return None
        q0 = 0
    else:
        q0, rem = ediv_emod(b0, a0)
        if rem != 0:
            return None
    qv = solve_int_linear(circ_mat(av), bv)
    if qv is None:
        return None
    return ZNI.psi(q0, qv)


def is_non_zero_divisor(a: ZNI) -> bool:
    a0, av = a.phi()
    if a0 == 0:
        return False
    _, _, _, _, D = diag_decomp(circ_mat(av))
    return all(D[i][i] != 0 for i in range(a.n))


def div_rem_zni(a: ZNI, b: ZNI) -> Tuple[ZNI, ZNI]:
    a0, av = a.phi()
    b0, bv = b.phi()
    U, Uinv, V, _, D = diag_decomp(circ_mat(av))
    q0, r0 = ediv_emod(b0, a0)
    b_prime = mat_vec(U, bv)
    w = []
    s = []
    for i in range(a.n):
        qi, ri = ediv_emod(b_prime[i], D[i][i])
        w.append(qi)
        s.append(ri)
    q = ZNI.psi(q0, mat_vec(V, w))
    r = ZNI.psi(r0, mat_vec(Uinv, s))
    return q, r


def solve_lin_cong_zni(a: ZNI, b: ZNI, m: ZNI) -> Optional[Tuple[ZNI, ZNI]]:
    a0, av = a.phi()
    b0, bv = b.phi()
    m0, mv = m.phi()
    s = solve_int_linear([[a0, -m0]], [b0])
    if s is None:
        return None
    ca = circ_mat(av)
    cm = circ_mat(mv)
    aug = [ca[i] + [-cm[i][j] for j in range(a.n)] for i in range(a.n)]
    z = solve_int_linear(aug, bv)
    if z is None:
        return None
    x = ZNI.psi(s[0], z[: a.n])
    y = ZNI.psi(s[1], z[a.n :])
    return x, y


def solve_sys_lin_cong_zni(
    a_list: List[ZNI], b_list: List[ZNI], m_list: List[ZNI]
) -> Optional[Tuple[ZNI, List[ZNI]]]:
    k = len(a_list)
    n = a_list[0].n
    s_mat = [[0] * (1 + k) for _ in range(k)]
    s_rhs = [b_list[r].scalar for r in range(k)]
    for r in range(k):
        s_mat[r][0] = a_list[r].scalar
        s_mat[r][1 + r] = -m_list[r].scalar
    s = solve_int_linear(s_mat, s_rhs)
    if s is None:
        return None

    c_mat = [[0] * ((1 + k) * n) for _ in range(k * n)]
    c_rhs = [0] * (k * n)
    for r in range(k):
        ca = circ_mat(a_list[r].phi()[1])
        cm = circ_mat(m_list[r].phi()[1])
        bv = b_list[r].phi()[1]
        for i in range(n):
            c_rhs[r * n + i] = bv[i]
            for j in range(n):
                c_mat[r * n + i][j] = ca[i][j]
                c_mat[r * n + i][(1 + r) * n + j] = -cm[i][j]
    z = solve_int_linear(c_mat, c_rhs)
    if z is None:
        return None
    x = ZNI.psi(s[0], z[:n])
    ys = [ZNI.psi(s[1 + r], z[(1 + r) * n : (2 + r) * n]) for r in range(k)]
    return x, ys


def run_computational_verification() -> None:
    print("[3/3] Running independent Python computational verification...")
    rng = random.Random(20223)

    # Tricky zero-divisor edge cases in Z_2(I)
    # In Z_2(I), I_2 is index 0, I_1 is index 1.
    # Let a = 1 + I_1 (phi = (1, [1, 1])), m = 1 - I_1 (phi = (1, [1, -1])), b = 2 I_2 (phi = (0, [2, 0]))
    a_zd = ZNI(0, [1, 1])      # phi = (0, [1, 1]) -> zero-divisor in both Z and Z[C_2]
    m_zd = ZNI(0, [1, -1])     # phi = (0, [1, -1]) -> zero-divisor in both Z and Z[C_2]
    b_zd = ZNI(0, [2, 0])      # phi = (0, [2, 0])
    assert not is_non_zero_divisor(a_zd)
    assert not is_non_zero_divisor(m_zd)
    assert divide_zni(a_zd, b_zd) is None  # (1+g) does not divide 2 in Z[C_2]
    res_zd = solve_lin_cong_zni(a_zd, b_zd, m_zd)
    assert res_zd is not None
    x_zd, y_zd = res_zd
    assert a_zd * x_zd - m_zd * y_zd == b_zd

    # Unsolvable congruence with zero divisors: (1+g)x - (1-g)y = 1 has no integer solution
    b_unsolv = ZNI(0, [1, 0])
    assert solve_lin_cong_zni(a_zd, b_unsolv, m_zd) is None

    total_div = 0
    total_divrem = 0
    total_cong = 0
    total_sys = 0

    for n in range(1, 7):
        def rand_zni(lo: int = -4, hi: int = 4) -> ZNI:
            return ZNI(rng.randint(lo, hi), [rng.randint(lo, hi) for _ in range(n)])

        # Ring isomorphism & exact division tests
        for _ in range(80):
            a = rand_zni()
            b = rand_zni()
            q_true = rand_zni()
            # Test phi/psi round-trip and homomorphism
            assert ZNI.psi(*a.phi()) == a
            prod = a * q_true
            pa, pq, pp = a.phi(), q_true.phi(), prod.phi()
            assert pa[0] * pq[0] == pp[0]
            assert mat_vec(circ_mat(pa[1]), pq[1]) == pp[1]

            # Solvable exact division
            q_found = divide_zni(a, prod)
            assert q_found is not None
            assert a * q_found == prod
            total_div += 1

            # Arbitrary division query
            q_arb = divide_zni(a, b)
            if q_arb is not None:
                assert a * q_arb == b
            total_div += 1

            # Canonical division with remainder for non-zero-divisors
            if is_non_zero_divisor(a):
                q_r, rem = div_rem_zni(a, b)
                assert a * q_r + rem == b
                U, _, _, _, D = diag_decomp(circ_mat(a.phi()[1]))
                assert 0 <= rem.scalar < abs(a.scalar)
                ur = mat_vec(U, rem.phi()[1])
                for i in range(n):
                    assert 0 <= ur[i] < abs(D[i][i])
                assert (rem == ZNI.zero(n)) == (q_arb is not None)
                total_divrem += 1

            # Solvable linear congruence
            m = rand_zni()
            x_true = rand_zni()
            y_true = rand_zni()
            b_solv = a * x_true - m * y_true
            sol = solve_lin_cong_zni(a, b_solv, m)
            assert sol is not None
            assert a * sol[0] - m * sol[1] == b_solv
            total_cong += 1

            # Arbitrary linear congruence
            sol_arb = solve_lin_cong_zni(a, b, m)
            if sol_arb is not None:
                assert a * sol_arb[0] - m * sol_arb[1] == b
            total_cong += 1

        # Simultaneous systems of linear congruences (k = 2, 3 for n <= 4; k = 2 for n = 5, 6)
        ks = (2, 3) if n <= 4 else (2,)
        for k in ks:
            for _ in range(10):
                a_list = [rand_zni(-3, 3) for _ in range(k)]
                m_list = [rand_zni(-3, 3) for _ in range(k)]
                x_true = rand_zni(-3, 3)
                y_list = [rand_zni(-3, 3) for _ in range(k)]
                b_list = [a_list[r] * x_true - m_list[r] * y_list[r] for r in range(k)]
                sys_sol = solve_sys_lin_cong_zni(a_list, b_list, m_list)
                assert sys_sol is not None
                xs, ys = sys_sol
                for r in range(k):
                    assert a_list[r] * xs - m_list[r] * ys[r] == b_list[r]
                total_sys += 1

    print(
        f"    Verified {total_div} division checks, {total_divrem} canonical divRem checks, "
        f"{total_cong} linear congruence checks, and {total_sys} simultaneous system checks "
        f"across n = 1..6 (including zero-divisor edge cases)."
    )


def main() -> None:
    run_hygiene_audit()
    run_lean_verification()
    run_computational_verification()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
