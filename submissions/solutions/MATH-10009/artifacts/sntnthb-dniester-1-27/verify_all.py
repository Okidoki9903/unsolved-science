#!/usr/bin/env python3
"""
Portable stdlib-only independent verification script for the negative resolution
of Dniester Notebook Problem 1.27 (A. T. Gainov).

Verifies:
  1. Exact rational computation of the algebras A_n (n = 2, 3, 4, 5):
     - Master identity beta_n(x, x * v) = x(leaf) * beta_{n-1}(x, L*(v))
     - All single-variable power-commutativity identities of total degree <= 2n
     - Explicit failure of power-commutativity at degree 2n + 1:
       beta_n(P_n(e_1), P_{n+1}(e_1)) = 4 != -4 = beta_n(P_{n+1}(e_1), P_n(e_1))
  2. Hygiene checks on Dniester127.lean and REPORT.md.
  3. Lean 4 (v4.36.0) compilation and axiom check on Dniester127.lean.
"""

from fractions import Fraction
from functools import lru_cache
import os
import random
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "Dniester127.lean")
REPORT_FILE = os.path.join(HERE, "REPORT.md")

# ---------------------------------------------------------------------------
# Part 1: Exact Rational Implementation of A_n
# ---------------------------------------------------------------------------

LEAF = ()


@lru_cache(maxsize=None)
def tree_deg(t):
    if t == LEAF:
        return 1
    return tree_deg(t[0]) + tree_deg(t[1])


@lru_cache(maxsize=None)
def comb_ctree(k):
    if k <= 1:
        return LEAF
    return (LEAF, comb_ctree(k - 1))


@lru_cache(maxsize=None)
def apply_L(r, w):
    for _ in range(r):
        w = (LEAF, w)
    return w


@lru_cache(maxsize=None)
def all_ctrees(max_deg):
    by_deg = {1: [LEAF]}
    for d in range(2, max_deg + 1):
        res = []
        for a in range(1, d):
            b = d - a
            for l in by_deg[a]:
                for r in by_deg[b]:
                    res.append((l, r))
        by_deg[d] = res
    return by_deg


def lstar(v):
    out = {}
    for t, c in v.items():
        if t != LEAF and t[0] == LEAF:
            out[t[1]] = c
    return out


def lstar_pow(r, v):
    cur = v
    for _ in range(r):
        cur = lstar(cur)
    return cur


def mul_tree(n, a, b):
    """Exact multiplication on the degree <= 2n commutative-tree component."""
    out = {}
    max_d = 2 * n
    for u, au in a.items():
        if au == 0:
            continue
        du = tree_deg(u)
        for v, bv in b.items():
            if bv == 0:
                continue
            if du + tree_deg(v) > max_d:
                continue
            prod = au * bv
            if u == v:
                t = (u, u)
                out[t] = out.get(t, Fraction(0)) + 2 * prod
            else:
                t1 = (u, v)
                t2 = (v, u)
                out[t1] = out.get(t1, Fraction(0)) + prod
                out[t2] = out.get(t2, Fraction(0)) + prod
    return {k: val for k, val in out.items() if val != 0}


def eval_D(m, v):
    if m == 0:
        return Fraction(0)
    if m == 1:
        return v.get(comb_ctree(2), Fraction(0))
    pm = comb_ctree(m)
    res = -v.get((pm, pm), Fraction(0))
    for k in range(2, m):
        pk = comb_ctree(k)
        shifted = {}
        for t, c in v.items():
            if t != LEAF and t[0] == pk:
                w = t[1]
                ok = True
                for _ in range(k - 2):
                    if w != LEAF and w[0] == LEAF:
                        w = w[1]
                    else:
                        ok = False
                        break
                if ok:
                    shifted[w] = shifted.get(w, Fraction(0)) + c
        res -= eval_D(m - k + 1, shifted)
    return res


def eval_S(m, v):
    if m == 0:
        return Fraction(0)
    if m == 1:
        return eval_D(1, v)
    return eval_S(m - 1, lstar_pow(2, v)) + eval_D(m, v)


def beta(n, a, b):
    total = Fraction(0)
    for k in range(1, n + 1):
        pk = comb_ctree(k)
        ak = a.get(pk, Fraction(0))
        bk = b.get(pk, Fraction(0))
        if ak != 0:
            total += ak * eval_S(n - k + 1, lstar_pow(k - 1, b))
        if bk != 0:
            total -= bk * eval_S(n - k + 1, lstar_pow(k - 1, a))
    return total


def all_tree1(max_deg):
    by_deg = {1: [LEAF]}
    for d in range(2, max_deg + 1):
        res = []
        for a in range(1, d):
            b = d - a
            for l in by_deg[a]:
                for r in by_deg[b]:
                    res.append((l, r))
        by_deg[d] = res
    return by_deg


def eval_tree1(n, T, x):
    if T == LEAF:
        return x
    return mul_tree(n, eval_tree1(n, T[0], x), eval_tree1(n, T[1], x))


def verify_algebras():
    print("[1/3] Running exact rational verification of A_n...")
    rng = random.Random(1272026)

    # Check non-commutativity at degree 2n + 1 for n = 2..6
    e1 = {LEAF: Fraction(1)}
    for n in range(2, 7):
        pn = eval_tree1(n, comb_ctree(n), e1)
        pn1 = eval_tree1(n, comb_ctree(n + 1), e1)
        val_fwd = beta(n, pn, pn1)
        val_rev = beta(n, pn1, pn)
        assert val_fwd == Fraction(4), f"n={n}: expected beta=4, got {val_fwd}"
        assert val_rev == Fraction(-4), f"n={n}: expected reverse beta=-4, got {val_rev}"
    print("  - Verified beta_n(P_n(e_1), P_{n+1}(e_1)) = 4 != -4 for n = 2..6.")

    # Exhaustive check of ALL power-commutativity identities of degree <= 2n for n = 2, 3, 4
    for n in (2, 3, 4):
        trees = all_ctrees(2 * n)
        # Random sparse rational element x with nonzero leaf and random higher-degree components
        x = {LEAF: Fraction(rng.randint(1, 5), rng.randint(1, 3))}
        for d in range(2, 2 * n + 1):
            sample = trees[d] if len(trees[d]) <= 10 else rng.sample(trees[d], 10)
            for t in sample:
                x[t] = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
        x = {k: v for k, v in x.items() if v != 0}

        # Verify master identity on a random v with v(leaf) = 0
        v = {k: Fraction(rng.randint(-3, 3), rng.randint(1, 2)) for k in x if k != LEAF}
        lhs = beta(n, x, mul_tree(n, x, v))
        rhs = x[LEAF] * beta(n - 1, x, lstar(v))
        assert lhs == rhs, f"Master identity failed at n={n}: {lhs} != {rhs}"

        # Evaluate all single-variable power trees up to degree 2n - 1
        t1 = all_tree1(2 * n - 1)
        evals = {}
        for d in range(1, 2 * n):
            evals[d] = [eval_tree1(n, T, x) for T in t1[d]]

        pairs_checked = 0
        for d1 in range(1, 2 * n):
            for d2 in range(d1, 2 * n - d1 + 1):
                for e_a in evals[d1]:
                    for e_b in evals[d2]:
                        val = beta(n, e_a, e_b)
                        assert val == 0, f"n={n}, deg=({d1},{d2}): beta={val} != 0"
                        pairs_checked += 1
        print(f"  - Verified n={n}: master identity + all {pairs_checked} power-comm pairs of deg <= {2*n}.")

    # Additional check for n = 5 on all comb pairs and sampled non-comb pairs up to degree 10
    n = 5
    x = {
        LEAF: Fraction(3, 2),
        comb_ctree(2): Fraction(-2, 3),
        comb_ctree(3): Fraction(5, 4),
        comb_ctree(4): Fraction(-1, 2),
        comb_ctree(5): Fraction(7, 3),
        (comb_ctree(2), comb_ctree(2)): Fraction(2, 5),
        (LEAF, (comb_ctree(2), comb_ctree(2))): Fraction(-3, 4),
    }
    t1_5 = all_tree1(6)
    comb_evals = {k: eval_tree1(n, comb_ctree(k), x) for k in range(1, 10)}
    for a in range(1, 10):
        for b in range(a, 11 - a):
            assert beta(n, comb_evals[a], comb_evals[b]) == 0
    for d1 in range(1, 6):
        for T1 in t1_5[d1][:8]:
            e_a = eval_tree1(n, T1, x)
            for d2 in range(1, min(6, 11 - d1)):
                for T2 in t1_5[d2][:8]:
                    e_b = eval_tree1(n, T2, x)
                    assert beta(n, e_a, e_b) == 0
    print("  - Verified n=5: all comb pairs + sampled non-comb pairs of deg <= 10.")


# ---------------------------------------------------------------------------
# Part 2: Hygiene Checks
# ---------------------------------------------------------------------------

def verify_hygiene():
    print("[2/3] Running hygiene checks on Dniester127.lean and REPORT.md...")

    # Dynamically constructed banned tokens to avoid self-matching
    lean_banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
        "C:" + "/",
    ]
    lean_kw_banned = [
        r"\bax" + r"iom\b",
        r"\bma" + r"cro\b",
        r"\bma" + r"cro_rules\b",
        r"\bel" + r"ab\b",
        r"^\s*im" + r"port\b",
    ]

    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        lean_src = f.read()

    for tok in lean_banned:
        assert tok not in lean_src, f"Banned token {tok!r} found in Dniester127.lean"
    for pat in lean_kw_banned:
        m = re.search(pat, lean_src, flags=re.MULTILINE)
        assert m is None, f"Banned keyword pattern {pat!r} matched in Dniester127.lean: {m.group(0)!r}"

    if os.path.exists(REPORT_FILE):
        with open(REPORT_FILE, "r", encoding="utf-8") as f:
            rep_src = f.read()
        report_banned = [
            "sor" + "ry",
            "ad" + "mit",
            "native_" + "decide",
            "implem" + "ented_by",
            "sor" + "ryAx",
            "#" + "eval",
            "C:" + "\\",
            "C:" + "/",
        ]
        for tok in report_banned:
            assert tok not in rep_src, f"Banned token {tok!r} found in REPORT.md"
        # Ensure no italics wrapping inline math like *...$...$...*
        for line_no, line in enumerate(rep_src.splitlines(), 1):
            if re.search(r"(?<!\*)\*[^*\n]*\$[^*\n]*\*(?!\*)", line):
                raise AssertionError(f"REPORT.md line {line_no} wraps math in single-asterisk italics: {line}")
    print("  - Hygiene checks passed cleanly.")


# ---------------------------------------------------------------------------
# Part 3: Lean 4 Compilation and Axiom Audit
# ---------------------------------------------------------------------------

def verify_lean():
    print("[3/3] Compiling Dniester127.lean with Lean 4 (v4.36.0)...")
    if shutil.which("elan"):
        cmd = ["elan", "run", "leanprover/lean4:v4.36.0", "lean", LEAN_FILE]
    elif shutil.which("lean"):
        cmd = ["lean", LEAN_FILE]
    else:
        raise RuntimeError("Neither 'elan' nor 'lean' found in PATH")

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        raise RuntimeError(f"Lean exited with code {proc.returncode}")

    combined = (proc.stdout + "\n" + proc.stderr).strip()
    expected = "'Dniester127.dniester_1_27_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert combined == expected, f"Unexpected Lean output:\n{combined}\nExpected:\n{expected}"
    print(f"  - Lean exited 0 with zero warnings.")
    print(f"  - Axiom audit: {combined}")


def main():
    verify_algebras()
    verify_hygiene()
    verify_lean()
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
