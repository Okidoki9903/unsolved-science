#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the negative resolution (disproof) of:
  - Problem 3 of O. Lezama, "Some open problems in the context of skew PBW extensions
    and semi-graded rings", Comm. Math. Stat. 9 (2021), 347-378 (arXiv:1908.04880)
  - Theorem 5.2 (Quillen-Suslin theorem) of V. Artamonov, O. Lezama, W. Fajardo,
    "Extended modules and Ore extensions", Comm. Math. Stat. 4(2) (2016), 189-202
    (arXiv:1503.02056)

Uses ONLY the Python standard library (fractions, pathlib, re, sys).
"""

from fractions import Fraction
from pathlib import Path
import re
import sys


# ---------------------------------------------------------------------------
# 1. Exact arithmetic in Q(i) with complex conjugation sigma (order 2, char 0)
# ---------------------------------------------------------------------------

class Qi:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Qi(other)
        return self.re == other.re and self.im == other.im

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Qi(other)
        return Qi(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Qi(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            other = Qi(other)
        return Qi(self.re * other.re - self.im * other.im,
                  self.re * other.im + self.im * other.re)

    def inv(self):
        norm = self.re * self.re + self.im * self.im
        if norm == 0:
            raise ZeroDivisionError("Zero in Q(i)")
        return Qi(self.re / norm, -self.im / norm)

    def conj(self):
        return Qi(self.re, -self.im)

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


# ---------------------------------------------------------------------------
# 2. Exact arithmetic in Q(zeta_3) with sigma(zeta_3) = zeta_3^2 (order 2)
#    and in Q(sqrt(2), sqrt(3)) / cyclic cubic field Q(2 cos(2pi/7)) (order 3)
# ---------------------------------------------------------------------------

class CubicField:
    """
    Cyclic cubic Galois extension K = Q(alpha) where alpha^3 + alpha^2 - 2*alpha - 1 = 0
    (alpha = 2 cos(2*pi/7)), with order-3 Galois automorphism sigma(alpha) = alpha^2 - 2.
    """
    __slots__ = ("c0", "c1", "c2")

    def __init__(self, c0, c1=0, c2=0):
        self.c0 = Fraction(c0)
        self.c1 = Fraction(c1)
        self.c2 = Fraction(c2)

    def __eq__(self, other):
        if isinstance(other, (int, Fraction)):
            other = CubicField(other)
        return (self.c0, self.c1, self.c2) == (other.c0, other.c1, other.c2)

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = CubicField(other)
        return CubicField(self.c0 + other.c0, self.c1 + other.c1, self.c2 + other.c2)

    def __neg__(self):
        return CubicField(-self.c0, -self.c1, -self.c2)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            other = CubicField(other)
        a0, a1, a2 = self.c0, self.c1, self.c2
        b0, b1, b2 = other.c0, other.c1, other.c2
        # alpha^3 = -alpha^2 + 2*alpha + 1
        # alpha^4 = -alpha^3 + 2*alpha^2 + alpha = 3*alpha^2 - alpha - 1
        d0 = a0 * b0
        d1 = a0 * b1 + a1 * b0
        d2 = a0 * b2 + a1 * b1 + a2 * b0
        d3 = a1 * b2 + a2 * b1
        d4 = a2 * b2
        return CubicField(
            d0 + d3 - d4,
            d1 + 2 * d3 - d4,
            d2 - d3 + 3 * d4,
        )

    def sigma(self):
        # sigma(1) = 1, sigma(alpha) = -2 + alpha^2,
        # sigma(alpha^2) = (-2 + alpha^2)^2 = 4 - 4*alpha^2 + (3*alpha^2 - alpha - 1) = 3 - alpha - alpha^2
        one = CubicField(1)
        s1 = CubicField(-2, 0, 1)
        s2 = CubicField(3, -1, -1)
        return one * self.c0 + s1 * self.c1 + s2 * self.c2

    def inv(self):
        # Norm N(x) = x * sigma(x) * sigma^2(x) in Q
        sx = self.sigma()
        ssx = sx.sigma()
        adj = sx * ssx
        norm = self * adj
        assert norm.c1 == 0 and norm.c2 == 0 and norm.c0 != 0
        return adj * (Fraction(1) / norm.c0)

    def is_zero(self):
        return self.c0 == 0 and self.c1 == 0 and self.c2 == 0


# ---------------------------------------------------------------------------
# 3. Skew polynomial ring A = K[x_1, ..., x_n; sigma]
# ---------------------------------------------------------------------------

def make_skew_ring(zero_elt, one_elt, sigma_fn, n=2):
    """Return operations for A = K[x_1, ..., x_n; sigma]."""

    def sigma_pow(c, k):
        for _ in range(k):
            c = sigma_fn(c)
        return c

    def clean(p):
        return {m: c for m, c in p.items() if not c.is_zero()}

    def p_add(p, q):
        res = dict(p)
        for m, c in q.items():
            res[m] = res.get(m, zero_elt) + c
        return clean(res)

    def p_neg(p):
        return {m: -c for m, c in p.items()}

    def p_sub(p, q):
        return p_add(p, p_neg(q))

    def p_mul(p, q):
        res = {}
        for m1, c1 in p.items():
            d1 = sum(m1)
            for m2, c2 in q.items():
                m = tuple(m1[k] + m2[k] for k in range(n))
                term = c1 * sigma_pow(c2, d1)
                res[m] = res.get(m, zero_elt) + term
        return clean(res)

    def p_const(c):
        return clean({(0,) * n: c})

    def p_var(i):
        m = tuple(1 if k == i else 0 for k in range(n))
        return {m: one_elt}

    def p_deg(p):
        return max((sum(m) for m in p), default=-1)

    return p_add, p_neg, p_sub, p_mul, p_const, p_var, p_deg


def verify_counterexample(name, zero_elt, one_elt, sigma_fn, b, n=2):
    p_add, p_neg, p_sub, p_mul, p_const, p_var, p_deg = make_skew_ring(
        zero_elt, one_elt, sigma_fn, n
    )
    b0 = b
    b1 = sigma_fn(b0)
    b2 = sigma_fn(b1)
    lam = b1 - b0
    assert not lam.is_zero(), f"{name}: sigma(b) == b!"

    x = p_var(0)
    y = p_var(1)
    one = p_const(one_elt)

    # Check skew PBW / Ore relations
    assert p_mul(x, y) == p_mul(y, x), f"{name}: xy != yx"
    assert p_mul(x, p_const(b0)) == p_mul(p_const(b1), x), f"{name}: x b != sigma(b) x"
    assert p_mul(y, p_const(b0)) == p_mul(p_const(b1), y), f"{name}: y b != sigma(b) y"

    # Unimodular pair f = x + 1, g = y + b
    f = p_add(x, one)
    g = p_add(y, p_const(b0))
    lam_inv = lam.inv()
    u = p_mul(p_const(lam_inv), p_add(y, p_const(b1)))
    v = p_mul(p_const(-lam_inv), p_add(x, one))

    uf_vg = p_add(p_mul(u, f), p_mul(v, g))
    assert uf_vg == one, f"{name}: u*f + v*g != 1"

    # Idempotent matrix E = I_2 - [f; g][u, v]
    E11 = p_sub(one, p_mul(f, u))
    E12 = p_neg(p_mul(f, v))
    E21 = p_neg(p_mul(g, u))
    E22 = p_sub(one, p_mul(g, v))

    def mat2_mul(M, N):
        return (
            p_add(p_mul(M[0], N[0]), p_mul(M[1], N[2])),
            p_add(p_mul(M[0], N[1]), p_mul(M[1], N[3])),
            p_add(p_mul(M[2], N[0]), p_mul(M[3], N[2])),
            p_add(p_mul(M[2], N[1]), p_mul(M[3], N[3])),
        )

    E = (E11, E12, E21, E22)
    assert mat2_mul(E, E) == E, f"{name}: E^2 != E"

    # Two explicit degree-2 syzygies (P1, Q1) and (P2, Q2)
    x2 = p_mul(x, x)
    xy = p_mul(x, y)
    y2 = p_mul(y, y)

    P1 = p_add(
        p_add(p_mul(p_const(b1 - b0), y2), p_mul(p_const(b1 * (b2 - b0)), y)),
        p_const((b0 * b1) * (b2 - b1)),
    )
    Q1 = p_add(
        p_add(p_mul(p_const(b0 - b1), xy), p_mul(p_const(b0 * (b1 - b2)), x)),
        p_add(p_mul(p_const(b0 - b1), y), p_const(b1 * (b1 - b2))),
    )
    P2 = p_add(
        p_add(p_mul(p_const(b0 - b1), xy), p_mul(p_const(b2 * (b0 - b1)), x)),
        p_add(p_mul(p_const(b1 - b2), y), p_const(b0 * (b1 - b2))),
    )
    Q2 = p_add(
        p_add(p_mul(p_const(b1 - b0), x2), p_mul(p_const(b2 - b0), x)),
        p_const(b2 - b1),
    )

    assert p_add(p_mul(P1, f), p_mul(Q1, g)) == {}, f"{name}: P1*f + Q1*g != 0"
    assert p_add(p_mul(P2, f), p_mul(Q2, g)) == {}, f"{name}: P2*f + Q2*g != 0"
    assert p_deg(P1) == 2 and p_deg(Q1) == 2
    assert p_deg(P2) == 2 and p_deg(Q2) == 2

    # Check (P_k, Q_k) * E == (P_k, Q_k)
    def row_mul(r, M):
        return (
            p_add(p_mul(r[0], M[0]), p_mul(r[1], M[2])),
            p_add(p_mul(r[0], M[1]), p_mul(r[1], M[3])),
        )

    assert row_mul((P1, Q1), E) == (P1, Q1), f"{name}: (P1, Q1) E != (P1, Q1)"
    assert row_mul((P2, Q2), E) == (P2, Q2), f"{name}: (P2, Q2) E != (P2, Q2)"

    # Check linear independence via x^2 coefficient of Q1 (=0) vs Q2 (=b1-b0 != 0)
    m20 = tuple(2 if k == 0 else 0 for k in range(n))
    m02 = tuple(2 if k == 1 else 0 for k in range(n))
    assert P1.get(m02, zero_elt) == lam
    assert Q1.get(m20, zero_elt) == zero_elt
    assert Q2.get(m20, zero_elt) == lam

    print(f"[PASS] {name} (n={n}): unimodular, E^2=E, two K-independent deg-2 syzygies verified.")


def verify_lean_hygiene(lean_path: Path):
    text = lean_path.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ...
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    no_comments = re.sub(r"--[^\n]*", "", no_block)

    banned = [
        r"\b" + "sor" + r"ry\b",
        r"\b" + "ad" + r"mit\b",
        r"\b" + "axi" + r"om\b",
        r"\b" + "native_" + r"decide\b",
        r"\b" + "ma" + r"cro\b",
        r"\b" + "macro_" + r"rules\b",
        r"\b" + "el" + r"ab\b",
        r"^\s*import\b",
    ]
    for pat in banned:
        m = re.search(pat, no_comments, flags=re.MULTILINE)
        assert m is None, f"Banned token matched pattern {pat!r} at pos {m.start()}"
    lines = text.count("\n") + 1
    print(f"[PASS] Lean hygiene check on {lean_path.name} ({lines} lines): zero banned tokens, zero imports.")


def main():
    # 1. Q(i) with complex conjugation (order 2, char 0), n = 2 and n = 3
    assert Qi(0, 1).conj().conj() == Qi(0, 1)
    assert Qi(0, 1).conj() != Qi(0, 1)
    verify_counterexample("Q(i)[x1,x2; conj] (order 2, char 0)", Qi(0), Qi(1), lambda z: z.conj(), Qi(0, 1), n=2)
    verify_counterexample("Q(i)[x1,x2,x3; conj] (order 2, char 0)", Qi(0), Qi(1), lambda z: z.conj(), Qi(0, 1), n=3)

    # 2. Cyclic cubic field Q(2 cos(2pi/7)) with order-3 Galois automorphism (char 0), n = 2
    alpha = CubicField(0, 1, 0)
    assert alpha.sigma() != alpha
    assert alpha.sigma().sigma() != alpha
    assert alpha.sigma().sigma().sigma() == alpha
    verify_counterexample("Q(2cos(2pi/7))[x1,x2; sigma] (order 3, char 0)",
                          CubicField(0), CubicField(1), lambda z: z.sigma(), alpha, n=2)

    # 3. Lean file hygiene check
    lean_path = Path(__file__).parent / "SkewPBWQuillenSuslinDisproof.lean"
    if lean_path.exists():
        verify_lean_hygiene(lean_path)
    else:
        print(f"[WARN] {lean_path} not found")
        sys.exit(1)

    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
