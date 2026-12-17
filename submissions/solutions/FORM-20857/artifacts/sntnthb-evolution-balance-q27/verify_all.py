#!/usr/bin/env python3
"""
Independent computational verification and Lean 4 build/hygiene harness for:
  Question 27 (q:invariants), balance subquestion, arXiv:2610.22248
  ("Is the balance independent of the natural basis for arbitrary (possibly degenerate)
   evolution algebras?")

Portable stdlib-only script.
"""

from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "EvolutionBalanceQ27.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"


# ---------------------------------------------------------------------------
# 1. Exact Field Arithmetic (Q and F_p)
# ---------------------------------------------------------------------------

class ModField:
    """Exact arithmetic in F_p."""
    def __init__(self, p: int):
        self.p = p

    def zero(self):
        return 0

    def one(self):
        return 1 % self.p

    def neg(self, a):
        return (-a) % self.p

    def add(self, a, b):
        return (a + b) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def is_zero(self, a):
        return (a % self.p) == 0

    def name(self):
        return f"F_{self.p}"


class RatField:
    """Exact arithmetic in Q."""
    def zero(self):
        return Fraction(0)

    def one(self):
        return Fraction(1)

    def neg(self, a):
        return -a

    def add(self, a, b):
        return a + b

    def mul(self, a, b):
        return a * b

    def is_zero(self, a):
        return a == 0

    def name(self):
        return "Q"


def mat_mul(F, A, B):
    n = len(A)
    out = [[F.zero() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = F.zero()
            for r in range(n):
                acc = F.add(acc, F.mul(A[i][r], B[r][j]))
            out[i][j] = acc
    return out


def is_identity(F, A):
    n = len(A)
    for i in range(n):
        for j in range(n):
            target = F.one() if i == j else F.zero()
            if A[i][j] != target:
                return False
    return True


def evo_mul(F, M, x, y):
    n = len(M)
    out = [F.zero() for _ in range(n)]
    for k in range(n):
        acc = F.zero()
        for i in range(n):
            acc = F.add(acc, F.mul(F.mul(x[i], y[i]), M[i][k]))
        out[k] = acc
    return out


def check_natural_basis_change(F, M, P, Pinv, M_new):
    n = len(M)
    assert is_identity(F, mat_mul(F, P, Pinv)), f"P * Pinv != I over {F.name()}"
    assert is_identity(F, mat_mul(F, Pinv, P)), f"Pinv * P != I over {F.name()}"
    # Orthogonality: f_i * f_j = 0 for i != j
    for i in range(n):
        for j in range(n):
            if i != j:
                prod = evo_mul(F, M, P[i], P[j])
                assert all(F.is_zero(v) for v in prod), f"f_{i} * f_{j} != 0 over {F.name()}"
    # Squares: f_i^2 = sum_j M_new[i][j] f_j
    for i in range(n):
        lhs = evo_mul(F, M, P[i], P[i])
        rhs = [F.zero() for _ in range(n)]
        for s in range(n):
            acc = F.zero()
            for j in range(n):
                acc = F.add(acc, F.mul(M_new[i][j], P[j][s]))
            rhs[s] = acc
        assert lhs == rhs, f"f_{i}^2 mismatch over {F.name()}: {lhs} != {rhs}"


def compute_graph_balance(F, M) -> int:
    """
    Compute the exact balance of the attached digraph Gamma(A, B):
      gcd of |#forward - #backward| over all cycles of the underlying undirected graph,
      computed via fundamental cycles of a spanning forest (which generate H_1(Gamma; Z)).
    """
    n = len(M)
    edges = []
    adj = [[] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if not F.is_zero(M[u][v]):
                edges.append((u, v))
                adj[u].append((v, 1))
                adj[v].append((u, -1))
    pot = [None] * n
    g = 0
    for start in range(n):
        if pot[start] is not None:
            continue
        pot[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, delta in adj[u]:
                if pot[v] is None:
                    pot[v] = pot[u] + delta
                    stack.append(v)
                else:
                    cycle_bal = abs(pot[u] + delta - pot[v])
                    g = math.gcd(g, cycle_bal)
    return g


def verify_algebraic_constructions():
    fields = [RatField(), ModField(2), ModField(3), ModField(5), ModField(7)]
    for F in fields:
        z, o, no = F.zero(), F.one(), F.neg(F.one())

        # Theorem 1: 3-dim weakly connected, balance 2 -> 1
        M1 = [
            [z, o, o],
            [o, z, z],
            [z, z, z],
        ]
        P1 = [
            [o, z, o],
            [z, o, z],
            [z, z, o],
        ]
        P1inv = [
            [o, z, no],
            [z, o, z],
            [z, z, o],
        ]
        M1p = [
            [z, o, o],
            [o, z, no],
            [z, z, z],
        ]
        check_natural_basis_change(F, M1, P1, P1inv, M1p)
        b1 = compute_graph_balance(F, M1)
        b1p = compute_graph_balance(F, M1p)
        assert (b1, b1p) == (2, 1), f"A1 failed over {F.name()}: {(b1, b1p)}"

        # Theorem 2: 3-dim indecomposable nilpotent, balance 0 -> 1
        M2 = [
            [z, o, z],
            [z, z, o],
            [z, z, z],
        ]
        P2 = [
            [o, z, z],
            [z, o, o],
            [z, z, o],
        ]
        P2inv = [
            [o, z, z],
            [z, o, no],
            [z, z, o],
        ]
        M2p = [
            [z, o, no],
            [z, z, o],
            [z, z, z],
        ]
        check_natural_basis_change(F, M2, P2, P2inv, M2p)
        b2 = compute_graph_balance(F, M2)
        b2p = compute_graph_balance(F, M2p)
        assert (b2, b2p) == (0, 1), f"A2 failed over {F.name()}: {(b2, b2p)}"

        # Theorem 3: Infinite family A^(k) for k = 2..12, balance k -> 1
        for k in range(2, 13):
            n = k + 2
            Mk = [[z for _ in range(n)] for _ in range(n)]
            for i in range(k - 1):
                Mk[i][i + 1] = o
            Mk[k - 1][0] = o
            Mk[k - 1][k] = o
            Mk[k][k + 1] = o

            Pk = [[o if i == j else z for j in range(n)] for i in range(n)]
            Pkinv = [[o if i == j else z for j in range(n)] for i in range(n)]
            for i in range(k):
                Pk[i][k + 1] = o
                Pkinv[i][k + 1] = no

            Mkp = [[z for _ in range(n)] for _ in range(n)]
            for i in range(k - 1):
                Mkp[i][i + 1] = o
                Mkp[i][k + 1] = no
            Mkp[k - 1][0] = o
            Mkp[k - 1][k] = o
            Mkp[k - 1][k + 1] = no
            Mkp[k][k + 1] = o

            check_natural_basis_change(F, Mk, Pk, Pkinv, Mkp)
            bk = compute_graph_balance(F, Mk)
            bkp = compute_graph_balance(F, Mkp)
            assert (bk, bkp) == (k, 1), f"A^({k}) failed over {F.name()}: {(bk, bkp)}"

    print("[PASS] Algebraic constructions verified over Q, F_2, F_3, F_5, F_7 (A1, A2, and A^(k) for k=2..12).")


def verify_dim2_sharpness():
    """Exhaustively check that every 2-dim degenerate evolution algebra over F_2 and F_3
    has strictly basis-independent balance across all natural bases."""
    for p in (2, 3):
        F = ModField(p)
        elems = list(range(p))
        # Generate all invertible 2x2 matrices over F_p
        gl2 = []
        for a in elems:
            for b in elems:
                for c in elems:
                    for d in elems:
                        det = (a * d - b * c) % p
                        if det != 0:
                            inv_det = pow(det, p - 2, p)
                            P = [[a, b], [c, d]]
                            Pinv = [
                                [(d * inv_det) % p, (-b * inv_det) % p],
                                [(-c * inv_det) % p, (a * inv_det) % p],
                            ]
                            gl2.append((P, Pinv))
        # Check all degenerate 2x2 structure matrices (at least one zero row)
        checked = 0
        for r00 in elems:
            for r01 in elems:
                for r10 in elems:
                    for r11 in elems:
                        if not ((r00 == 0 and r01 == 0) or (r10 == 0 and r11 == 0)):
                            continue
                        M = [[r00, r01], [r10, r11]]
                        base_bal = compute_graph_balance(F, M)
                        checked += 1
                        for P, Pinv in gl2:
                            prod = evo_mul(F, M, P[0], P[1])
                            if not all(F.is_zero(v) for v in prod):
                                continue
                            # Compute M' via M'[i] = evo_mul(M, P[i], P[i]) * Pinv
                            M_new = [[0, 0], [0, 0]]
                            for i in range(2):
                                sq = evo_mul(F, M, P[i], P[i])
                                for j in range(2):
                                    M_new[i][j] = (sq[0] * Pinv[0][j] + sq[1] * Pinv[1][j]) % p
                            bal_new = compute_graph_balance(F, M_new)
                            assert bal_new == base_bal, (
                                f"Dim-2 invariance failed over F_{p}: M={M}, P={P}, "
                                f"base={base_bal}, new={bal_new}"
                            )
        print(f"[PASS] Exhaustive dim-2 degenerate invariance verified over F_{p} ({checked} algebras, |GL_2|={len(gl2)}).")


# ---------------------------------------------------------------------------
# 2. Lean 4 Live Compilation and Axiom Verification
# ---------------------------------------------------------------------------

def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip() if TOOLCHAIN_FILE.exists() else ""
    if tc:
        tc_dir = tc.replace("/", "--").replace(":", "---")
        for exe in ("lean.exe", "lean"):
            cand = home / ".elan" / "toolchains" / tc_dir / "bin" / exe
            if cand.is_file():
                return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate `lean` executable. Set LEAN_BIN or install Lean 4 via elan.")


def verify_lean():
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, LEAN_FILE.name],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "EvolutionBalanceQ27.q27_counterexample_dim3_finite_balance",
        "EvolutionBalanceQ27.q27_counterexample_dim3_indecomposable_nilpotent",
        "EvolutionBalanceQ27.q27_counterexample_infinite_family_indecomposable",
        "EvolutionBalanceQ27.q27_dim1_degenerate_invariant",
        "EvolutionBalanceQ27.q27_dim2_degenerate_invariant",
    ]
    out = proc.stdout + "\n" + proc.stderr
    # Normalize multi-line axiom prints
    joined = re.sub(r"\n\s+", " ", out)
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", joined)
        assert m is not None, f"Missing #print axioms output for {thm}"
        ax_list = [a.strip() for a in m.group(1).split(",") if a.strip()]
        bad = [a for a in ax_list if a not in allowed_axioms]
        assert not bad, f"Disallowed axioms for {thm}: {bad}"
        print(f"[PASS] Lean verified {thm} -> axioms: {ax_list}")


# ---------------------------------------------------------------------------
# 3. Hygiene Checks (Zero Banned Tokens, Zero Forbidden Metaprogramming)
# ---------------------------------------------------------------------------

def verify_hygiene():
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lean_forbidden_kw = [
        r"\bma" + r"cro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
        r"^\s*ax" + r"iom\b",
    ]

    files_to_check = [
        p for p in ROOT.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"} or p.name == "lean-toolchain"
    ]
    for p in files_to_check:
        txt = p.read_text(encoding="utf-8")
        low = txt.lower()
        for tok in banned:
            if tok.lower() in low:
                raise AssertionError(f"Banned token detected in {p.name}")
        if p.suffix == ".lean":
            for pat in lean_forbidden_kw:
                if re.search(pat, txt, flags=re.M):
                    raise AssertionError(f"Forbidden Lean keyword matching {pat} in {p.name}")
            if re.search(r"^\s*import\s+", txt, flags=re.M):
                raise AssertionError(f"External import found in standalone file {p.name}")

    print(f"[PASS] Hygiene check passed across {len(files_to_check)} files.")


def main():
    verify_algebraic_constructions()
    verify_dim2_sharpness()
    verify_lean()
    verify_hygiene()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
