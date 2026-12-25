#!/usr/bin/env python3
"""
Portable stdlib-only verification suite for Problem 7.1(2) of The Lyapin's Notebook
(arXiv:2604.04763): "Characterize the pargoids of matrix units." (E. S. Lyapin)

Verifies:
1. Equivalence of intrinsic endpoint axioms (M1), (M2) with brute-force weak/strong
   matrix-unit representability on all small pargoids of size 2 and randomized pargoids
   of sizes 3 and 4.
2. Full matrix-unit pargoid characterization M(I) for |I| = 1, 2, 3, 4.
3. Counterexample family P_n (n = 3..15, |P_n| = 2n + 4):
   - P_n fails M1 (and hence is not even weakly representable in any M(I)),
   - Every induced subpargoid P_n \\ {y_j} (0 <= j < n) satisfies M1 and M2 and
     strongly embeds into M(Fin (n + 3)) via the explicit embedding dropEmbed.
4. Source hygiene checks on LyapinMatrixUnits.lean and REPORT.md.
"""

from collections import deque
from itertools import product
from pathlib import Path
import random
import sys


def endpoint_equiv(elems, mul):
    """Compute canonical endpoint equivalence classes on V(P) = {('L', a), ('R', a)}."""
    verts = [("L", a) for a in elems] + [("R", a) for a in elems]
    adj = {v: set() for v in verts}
    for (a, b), c in mul.items():
        for u, v in [(("R", a), ("L", b)), (("L", c), ("L", a)), (("R", c), ("R", b))]:
            adj[u].add(v)
            adj[v].add(u)
    comp = {}
    cid = 0
    for v in verts:
        if v not in comp:
            q = deque([v])
            comp[v] = cid
            while q:
                cur = q.popleft()
                for nxt in adj[cur]:
                    if nxt not in comp:
                        comp[nxt] = cid
                        q.append(nxt)
            cid += 1
    return comp


def check_M1_M2(elems, mul):
    """Check intrinsic axioms (M1) and (M2) via canonical endpoint equivalence."""
    comp = endpoint_equiv(elems, mul)
    seen = {}
    m1 = True
    for a in elems:
        pair = (comp[("L", a)], comp[("R", a)])
        if pair in seen:
            m1 = False
            break
        seen[pair] = a
    m2 = True
    for a in elems:
        for b in elems:
            if comp[("R", a)] == comp[("L", b)]:
                for c in elems:
                    if comp[("L", c)] == comp[("L", a)] and comp[("R", c)] == comp[("R", b)]:
                        if mul.get((a, b)) != c:
                            m2 = False
                            break
                if not m2:
                    break
        if not m2:
            break
    return m1, m2, comp


def verify_embedding(elems, mul, f):
    """Return (is_weak, is_strong) for a map f : elems -> I x I."""
    if len(set(f.values())) != len(elems):
        return False, False
    for (a, b), c in mul.items():
        fa, fb, fc = f[a], f[b], f[c]
        if not (fa[1] == fb[0] and fc[0] == fa[0] and fc[1] == fb[1]):
            return False, False
    is_strong = True
    for a in elems:
        for b in elems:
            fa, fb = f[a], f[b]
            if fa[1] == fb[0]:
                for c in elems:
                    if f[c] == (fa[0], fb[1]):
                        if mul.get((a, b)) != c:
                            is_strong = False
                            break
                if not is_strong:
                    break
        if not is_strong:
            break
    return True, is_strong


def test_exhaustive_size2():
    """Exhaustively test all 3^4 = 81 partial binary operations on a 2-element set."""
    elems = [0, 1]
    opts = [None, 0, 1]
    count_weak = 0
    count_strong = 0
    for vals in product(opts, repeat=4):
        mul = {}
        for idx, (a, b) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1)]):
            if vals[idx] is not None:
                mul[(a, b)] = vals[idx]
        m1, m2, comp = check_M1_M2(elems, mul)
        # Brute-force check over I = {0, 1, 2, 3} (sufficient since <= 2*2 = 4 endpoints)
        bf_weak = False
        bf_strong = False
        pairs = [(i, j) for i in range(4) for j in range(4)]
        for p0 in pairs:
            for p1 in pairs:
                if p0 == p1:
                    continue
                w, s = verify_embedding(elems, mul, {0: p0, 1: p1})
                if w:
                    bf_weak = True
                if s:
                    bf_strong = True
                if bf_weak and bf_strong:
                    break
            if bf_weak and bf_strong:
                break
        assert m1 == bf_weak, f"Weak mismatch on mul={mul}: M1={m1}, bf={bf_weak}"
        assert (m1 and m2) == bf_strong, f"Strong mismatch on mul={mul}: M1&M2={m1 and m2}, bf={bf_strong}"
        if m1:
            f_canon = {a: (comp[("L", a)], comp[("R", a)]) for a in elems}
            w, s = verify_embedding(elems, mul, f_canon)
            assert w and (s == m2)
            count_weak += 1
        if m1 and m2:
            count_strong += 1
    print(f"[PASS] Exhaustive size-2 pargoids (81 total): {count_weak} weak, {count_strong} strong")


def test_random_size3_and_4():
    """Verify canonical embedding matches M1/M2 on 500 random pargoids of sizes 3 and 4."""
    rng = random.Random(20260404)
    for size in (3, 4):
        elems = list(range(size))
        for _ in range(250):
            mul = {}
            for a in elems:
                for b in elems:
                    if rng.random() < 0.25:
                        mul[(a, b)] = rng.choice(elems)
            m1, m2, comp = check_M1_M2(elems, mul)
            f_canon = {a: (comp[("L", a)], comp[("R", a)]) for a in elems}
            w, s = verify_embedding(elems, mul, f_canon)
            assert w == m1, f"Size {size} weak mismatch"
            assert s == (m1 and m2), f"Size {size} strong mismatch"
    print("[PASS] Randomized size-3 and size-4 pargoids (500 cases)")


def test_full_matrix_units():
    """Verify full pargoid of matrix units M(Fin k) for k = 1, 2, 3, 4."""
    for k in range(1, 5):
        elems = [(i, j) for i in range(k) for j in range(k)]
        mul = {}
        for i, j in elems:
            for l in range(k):
                mul[((i, j), (j, l))] = (i, l)
        m1, m2, comp = check_M1_M2(elems, mul)
        assert m1 and m2
        # Check FullAxioms
        for a in elems:
            assert any(mul.get((e, a)) == a for e in elems)
            assert any(mul.get((a, f)) == a for f in elems)
        for a in elems:
            for b in elems:
                assert any((a, x) in mul and (x, b) in mul for x in elems)
        idx_set = set(comp.values())
        assert len(idx_set) == k
    print("[PASS] Full pargoids M(Fin k) for k = 1..4")


def build_Pn(n):
    """Build the finite pargoid P_n of size 2n + 4."""
    elems = (
        [("x", k) for k in range(n + 1)]
        + [("y", k) for k in range(n)]
        + [("u", 0), ("u'", 0), ("w", 0)]
    )
    mul = {}
    for k in range(n):
        mul[(("x", k), ("y", k))] = ("x", k + 1)
    mul[(("u", 0), ("x", 0))] = ("w", 0)
    mul[(("u'", 0), ("x", n))] = ("w", 0)
    return elems, mul


def drop_embedding(n, j, elems):
    """Explicit strong embedding dropEmbed of P_n \\ {y_j} into M(Fin (n + 3))."""
    A, B, C = n, n + 1, n + 2
    f = {}
    for e in elems:
        tag, k = e
        if tag == "u":
            f[e] = (C, A)
        elif tag == "u'":
            f[e] = (C, B)
        elif tag == "w":
            f[e] = (C, 0)
        elif tag == "x":
            f[e] = (A if k <= j else B, k % n)
        elif tag == "y":
            f[e] = (k % n, (k + 1) % n)
    return f


def test_counterexample_family():
    """Verify P_n fails M1 while every P_n \\ {y_j} strongly embeds into M(Fin (n + 3))."""
    for n in range(3, 16):
        elems, mul = build_Pn(n)
        assert len(elems) == 2 * n + 4
        m1, _, comp = check_M1_M2(elems, mul)
        assert not m1, f"P_{n} unexpectedly satisfied M1"
        assert comp[("L", ("u", 0))] == comp[("L", ("u'", 0))]
        assert comp[("R", ("u", 0))] == comp[("R", ("u'", 0))]
        for j in range(n):
            sub_elems = [e for e in elems if e != ("y", j)]
            sub_set = set(sub_elems)
            sub_mul = {
                (a, b): c for (a, b), c in mul.items()
                if a in sub_set and b in sub_set and c in sub_set
            }
            sm1, sm2, _ = check_M1_M2(sub_elems, sub_mul)
            assert sm1 and sm2, f"P_{n} \\ y_{j} failed M1/M2"
            f = drop_embedding(n, j, sub_elems)
            w, s = verify_embedding(sub_elems, sub_mul, f)
            assert w and s, f"dropEmbed failed on P_{n} \\ y_{j}"
    print("[PASS] Counterexample family P_n (n = 3..15): all fail M1, all drops strongly embed")


def test_hygiene():
    """Verify Lean 4 and REPORT.md source hygiene (dynamically constructed token list)."""
    here = Path(__file__).resolve().parent
    lean_path = here / "LyapinMatrixUnits.lean"
    report_path = here / "REPORT.md"

    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "ax" + "iom ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
        "im" + "port ",
        "C:" + "\\",
        "/Use" + "rs/",
    ]

    for path in (lean_path, report_path):
        if not path.exists():
            raise FileNotFoundError(f"Missing expected file: {path}")
        text = path.read_text(encoding="utf-8")
        for tok in banned:
            if tok in text:
                raise AssertionError(f"Banned token {tok!r} found in {path.name}")
    print("[PASS] Source hygiene checks passed for LyapinMatrixUnits.lean and REPORT.md")


def main():
    test_exhaustive_size2()
    test_random_size3_and_4()
    test_full_matrix_units()
    test_counterexample_family()
    test_hygiene()
    print("ALL VERIFICATIONS PASSED!")


if __name__ == "__main__":
    sys.exit(main())
