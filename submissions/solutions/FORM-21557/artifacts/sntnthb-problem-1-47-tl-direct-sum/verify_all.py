#!/usr/bin/env python3
r"""
Independent Python verification script for the disproof of Problem 1.47
from arXiv:0906.2621 ("Unsolved Problems in Ordered and Orderable Groups",
V. V. Bludov, A. M. W. Glass, V. M. Kopytov, N. Ya. Medvedev; Problem 1.47
by V. I. Pshenichnov).

Stdlib-only, portable across OSes.
Checks:
  1. Algebraic, lattice, and topological properties of the counterexample
     G = F \oplus F (F = \bigoplus_{n \in N} Z) with linear topology {U_k}.
  2. Continuity of +, -, sup, inf on exhaustive/random samples of finitely
     supported elements and perturbations in U_m.
  3. Closedness of A = F x {0}, B = {0} x F, and the partial order <=.
  4. Discreteness of A and B in the subspace topology, non-discreteness of G,
     and failure of continuity of the canonical projection pi_A : G -> A.
  5. Static audit of Problem147.lean for banned tokens and custom axioms.
"""

from pathlib import Path
import random
import re
import sys


def normalize(d: dict[int, int]) -> tuple[tuple[int, int], ...]:
    return tuple(sorted((k, v) for k, v in d.items() if v != 0))


def to_dict(x: tuple[tuple[int, int], ...]) -> dict[int, int]:
    return dict(x)


def support_bound(a: tuple[tuple[int, int], ...]) -> int:
    return 0 if not a else max(k for k, _ in a) + 1


def f_add(a, b):
    d = to_dict(a)
    for k, v in b:
        d[k] = d.get(k, 0) + v
    return normalize(d)


def f_neg(a):
    return tuple((k, -v) for k, v in a)


def f_sup(a, b):
    da, db = to_dict(a), to_dict(b)
    keys = set(da) | set(db)
    return normalize({k: max(da.get(k, 0), db.get(k, 0)) for k in keys})


def f_inf(a, b):
    da, db = to_dict(a), to_dict(b)
    keys = set(da) | set(db)
    return normalize({k: min(da.get(k, 0), db.get(k, 0)) for k in keys})


def f_le(a, b) -> bool:
    da, db = to_dict(a), to_dict(b)
    for k in set(da) | set(db):
        if da.get(k, 0) > db.get(k, 0):
            return False
    return True


def f_basis(k: int):
    return ((k, 1),)


def g_add(x, y):
    return (f_add(x[0], y[0]), f_add(x[1], y[1]))


def g_neg(x):
    return (f_neg(x[0]), f_neg(x[1]))


def g_diff(y, x):
    return g_add(y, g_neg(x))


def g_sup(x, y):
    return (f_sup(x[0], y[0]), f_sup(x[1], y[1]))


def g_inf(x, y):
    return (f_inf(x[0], y[0]), f_inf(x[1], y[1]))


def g_le(x, y) -> bool:
    return f_le(x[0], y[0]) and f_le(x[1], y[1])


def in_U(k: int, x) -> bool:
    da, db = to_dict(x[0]), to_dict(x[1])
    for n in set(da) | set(db):
        va, vb = da.get(n, 0), db.get(n, 0)
        if n < k:
            if va != 0 or vb != 0:
                return False
        else:
            if va != vb:
                return False
    return True


def rand_f(rng: random.Random, max_idx: int = 8, max_val: int = 5):
    d = {}
    for _ in range(rng.randint(0, 4)):
        d[rng.randint(0, max_idx)] = rng.randint(-max_val, max_val)
    return normalize(d)


def rand_g(rng: random.Random, max_idx: int = 8, max_val: int = 5):
    return (rand_f(rng, max_idx, max_val), rand_f(rng, max_idx, max_val))


def rand_U(rng: random.Random, k: int, extra: int = 6, max_val: int = 5):
    d = {}
    for _ in range(rng.randint(0, 4)):
        n = rng.randint(k, k + extra)
        d[n] = rng.randint(-max_val, max_val)
    v = normalize(d)
    return (v, v)


def run_math_checks() -> None:
    rng = random.Random(20261213)
    zero = ((), ())

    # 1. Check U_k is an l-subgroup and monotonic in k
    for k in range(6):
        assert in_U(k, zero)
        for _ in range(50):
            u = rand_U(rng, k)
            v = rand_U(rng, k)
            assert in_U(k, u) and in_U(k, v)
            assert in_U(k, g_add(u, v))
            assert in_U(k, g_neg(u))
            assert in_U(k, g_sup(u, v))
            assert in_U(k, g_inf(u, v))
            if k > 0:
                assert in_U(k - 1, u)

    # 2. Check continuity witnesses for +, -, sup, inf
    for _ in range(200):
        x = rand_g(rng)
        y = rand_g(rng)
        k = rng.randint(0, 6)
        m = max(k, support_bound(x[0]), support_bound(x[1]),
                support_bound(y[0]), support_bound(y[1]))
        u = rand_U(rng, m)
        v = rand_U(rng, m)
        x2 = g_add(x, u)
        y2 = g_add(y, v)
        assert in_U(k, g_diff(g_add(x2, y2), g_add(x, y)))
        assert in_U(k, g_diff(g_neg(x2), g_neg(x)))
        assert in_U(k, g_diff(g_sup(x2, y2), g_sup(x, y)))
        assert in_U(k, g_diff(g_inf(x2, y2), g_inf(x, y)))

    # 3. Check Hausdorff separation and closedness of A, B, and <=
    for _ in range(200):
        x = rand_g(rng)
        y = rand_g(rng)
        if x != y:
            dx0, dy0 = to_dict(x[0]), to_dict(y[0])
            dx1, dy1 = to_dict(x[1]), to_dict(y[1])
            diff_coords = [
                n for n in (set(dx0) | set(dy0) | set(dx1) | set(dy1))
                if dx0.get(n, 0) != dy0.get(n, 0) or dx1.get(n, 0) != dy1.get(n, 0)
            ]
            n0 = diff_coords[0]
            # (x + U_{n0+1}) and (y + U_{n0+1}) are disjoint
            for _ in range(10):
                z = g_add(x, rand_U(rng, n0 + 1))
                assert not in_U(n0 + 1, g_diff(z, y))
        if x[1] != ():
            n0 = x[1][0][0]
            for _ in range(10):
                z = g_add(x, rand_U(rng, n0 + 1))
                assert z[1] != ()  # disjoint from A
        if x[0] != ():
            n0 = x[0][0][0]
            for _ in range(10):
                z = g_add(x, rand_U(rng, n0 + 1))
                assert z[0] != ()  # disjoint from B
        if not g_le(x, y):
            dx0, dy0 = to_dict(x[0]), to_dict(y[0])
            dx1, dy1 = to_dict(x[1]), to_dict(y[1])
            bad = [
                n for n in (set(dx0) | set(dy0) | set(dx1) | set(dy1))
                if dx0.get(n, 0) > dy0.get(n, 0) or dx1.get(n, 0) > dy1.get(n, 0)
            ]
            n0 = bad[0]
            for _ in range(10):
                x2 = g_add(x, rand_U(rng, n0 + 1))
                y2 = g_add(y, rand_U(rng, n0 + 1))
                assert not g_le(x2, y2)

    # 4. Check A and B are discrete (U_0 \cap A = {0}, U_0 \cap B = {0})
    for _ in range(200):
        a = (rand_f(rng), ())
        b = ((), rand_f(rng))
        assert in_U(0, a) == (a == zero)
        assert in_U(0, b) == (b == zero)

    # 5. Check G is not discrete: delta_k = (e_k, e_k) in U_k \ {0},
    #    while its A-projection (e_k, 0) is NOT in U_0.
    for k in range(20):
        delta_k = (f_basis(k), f_basis(k))
        assert delta_k != zero
        assert in_U(k, delta_k)
        proj_a = (f_basis(k), ())
        assert not in_U(0, proj_a)

    print("[PASS] All mathematical, lattice, and topological checks succeeded.")


def run_lean_static_audit() -> None:
    lean_file = Path(__file__).resolve().parent / "Problem147.lean"
    text = lean_file.read_text(encoding="utf-8")

    banned = [
        "sor" + "ry", "ad" + "mit", "native_" + "decide", "implemented_" + "by",
        "sor" + "ryAx", "#ev" + "al", "macro_" + "rules", "C:" + "\\",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token found in Problem147.lean: {tok}"

    # Check no custom axiom declarations, macro, elab, or external imports
    for line_no, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        assert not re.match(r"^import\b", stripped), f"Unexpected import at line {line_no}"
        assert not re.match(r"^axiom\b", stripped), f"Custom axiom at line {line_no}"
        assert not re.match(r"^macro\b", stripped), f"Macro at line {line_no}"
        assert not re.match(r"^elab\b", stripped), f"Elab at line {line_no}"

    print(f"[PASS] Static audit of {lean_file.name} passed ({len(text.splitlines())} lines, 0 banned tokens).")


if __name__ == "__main__":
    run_math_checks()
    run_lean_static_audit()
    sys.exit(0)
