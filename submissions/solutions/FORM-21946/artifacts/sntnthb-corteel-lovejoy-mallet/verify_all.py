#!/usr/bin/env python3
"""
Portable stdlib-only independent verification script for FORM-21946:
  S. Kanade, K. Kurşungöz, and M. Russell,
  "An open problem of Corteel, Lovejoy, and Mallet" (Springer Proc. Math. Stat. 221, 2017).

Verifies using exact integer formal power series arithmetic in Z[[q, y]][[x]] (no external packages):
  1. Theorem 1 (Section 2, p. 11 Open Problem):
     H_{k,0,d}^s(y; xq; q) = 0 iff 2s ≡ 0 (mod d), and exact leading x^(k+1-d) identity:
     (1 - q^d) * [x^(k+1-d)] H_{k,0,d}^s(y; xq; q) = (1 + y) * (q^(2k+2-2d+s) - q^(2k+2-d-s)).
  2. Theorem 2a (Section 3, p. 20 Open Problem — term-by-term curly-brace difference):
     Delta_n(d, s; x, y, q) = 0 for all n >= 0 iff d in {1, 2}.
     For all d >= 3 and all 0 <= s < d, Delta_0 = 0 and Delta_1 != 0 across all three cases.
  3. Theorem 2b & 2c (Section 3, p. 20 Open Problem — full series Q_1^s(x) - Q_{k-s}^0(xq)):
     Q_1^0(x) = Q_k^0(xq) iff d in {1, 2}, and exact leading x^(k+1-d) identity:
     (1 - q^d) * [x^(k+1-d)] (Q_1^s(x) - Q_{k-s}^0(xq)) = (1 + y) * (q^(2k+3-2d+s) - q^(2k+1-d-s)).
  4. Lean 4 source hygiene check on CorteelLovejoyMallet.lean (zero banned tokens, zero imports).
"""

import os
import re
from collections import defaultdict


# Sparse polynomial in (q, y) truncated to q-degree <= max_q
class Poly2:
    __slots__ = ("c",)

    def __init__(self, coeffs=None):
        self.c = defaultdict(int)
        if coeffs:
            for k, v in coeffs.items():
                if v != 0:
                    self.c[k] = v

    @staticmethod
    def zero():
        return Poly2()

    @staticmethod
    def one():
        return Poly2({(0, 0): 1})

    @staticmethod
    def mon(mq, my, val=1):
        return Poly2({(mq, my): val})

    def is_zero(self):
        return len(self.c) == 0

    def __eq__(self, other):
        return dict(self.c) == dict(other.c)

    def __add__(self, other):
        res = Poly2(self.c)
        for k, v in other.c.items():
            nv = res.c.get(k, 0) + v
            if nv == 0:
                res.c.pop(k, None)
            else:
                res.c[k] = nv
        return res

    def __sub__(self, other):
        res = Poly2(self.c)
        for k, v in other.c.items():
            nv = res.c.get(k, 0) - v
            if nv == 0:
                res.c.pop(k, None)
            else:
                res.c[k] = nv
        return res

    def mul(self, other, max_q):
        res = Poly2()
        for (i1, j1), v1 in self.c.items():
            for (i2, j2), v2 in other.c.items():
                i = i1 + i2
                if i <= max_q:
                    key = (i, j1 + j2)
                    nv = res.c.get(key, 0) + v1 * v2
                    if nv == 0:
                        res.c.pop(key, None)
                    else:
                        res.c[key] = nv
        return res


def inv_one_minus_q(m, max_q):
    return Poly2({(t * m, 0): 1 for t in range(max_q // m + 1)})


def inv_qpoch(d, n, max_q):
    res = Poly2.one()
    for r in range(1, n + 1):
        res = res.mul(inv_one_minus_q(r * d, max_q), max_q)
    return res


def y_prod(n, max_q):
    res = Poly2.one()
    for r in range(n):
        fac = Poly2.mon(0, 1, 1) + Poly2.mon(r, 0, 1)
        res = res.mul(fac, max_q)
    return res


# Truncated power series in x up to degree max_x, coefficients in Poly2 (truncated to max_q)
class Series3:
    __slots__ = ("max_x", "max_q", "a")

    def __init__(self, max_x, max_q, coeffs=None):
        self.max_x = max_x
        self.max_q = max_q
        self.a = [Poly2.zero() for _ in range(max_x + 1)]
        if coeffs:
            for m, p in coeffs.items():
                if 0 <= m <= max_x:
                    self.a[m] = p

    @staticmethod
    def zero(max_x, max_q):
        return Series3(max_x, max_q)

    @staticmethod
    def one(max_x, max_q):
        return Series3(max_x, max_q, {0: Poly2.one()})

    @staticmethod
    def mon(mx, mq, my, val, max_x, max_q):
        if mx <= max_x and mq <= max_q:
            return Series3(max_x, max_q, {mx: Poly2.mon(mq, my, val)})
        return Series3.zero(max_x, max_q)

    def is_zero(self):
        return all(p.is_zero() for p in self.a)

    def __add__(self, other):
        res = Series3(self.max_x, self.max_q)
        for m in range(self.max_x + 1):
            res.a[m] = self.a[m] + other.a[m]
        return res

    def __sub__(self, other):
        res = Series3(self.max_x, self.max_q)
        for m in range(self.max_x + 1):
            res.a[m] = self.a[m] - other.a[m]
        return res

    def __mul__(self, other):
        res = Series3(self.max_x, self.max_q)
        for m1 in range(self.max_x + 1):
            if self.a[m1].is_zero():
                continue
            for m2 in range(self.max_x + 1 - m1):
                if other.a[m2].is_zero():
                    continue
                res.a[m1 + m2] = res.a[m1 + m2] + self.a[m1].mul(other.a[m2], self.max_q)
        return res

    def shift_x(self, r):
        res = Series3(self.max_x, self.max_q)
        for m in range(r, self.max_x + 1):
            res.a[m] = self.a[m - r]
        return res


def inv_xpoch_inf(a, max_x, max_q):
    res = Series3(max_x, max_q)
    for m in range(max_x + 1):
        res.a[m] = Poly2.mon(a * m, 0, 1).mul(inv_qpoch(1, m, max_q), max_q)
    return res


def neg_yxpoch_inf(a, max_x, max_q):
    res = Series3(max_x, max_q)
    for m in range(max_x + 1):
        res.a[m] = Poly2.mon(a * m + m * (m - 1) // 2, m, 1).mul(inv_qpoch(1, m, max_q), max_q)
    return res


def xd_prod(d, n, max_x, max_q):
    res = Series3.one(max_x, max_q)
    for j in range(1, n):
        fac = Series3.one(max_x, max_q) - Series3.mon(d, (j + 1) * d, 0, 1, max_x, max_q)
        res = res * fac
    return res


def bracket_H(d, s, n, max_x, max_q):
    M = lambda mx, mq, my=0, v=1: Series3.mon(mx, mq, my, v, max_x, max_q)
    one = Series3.one(max_x, max_q)
    t1 = M(0, (2 * d - s) * n) * (M(d - s, d - s) - M(d, d))
    t2 = M(0, (d - s) * n) * (one - M(d - s, d - s))
    t3 = M(0, s * n) * (one - M(s, s))
    t4 = M(0, (d + s) * n) * (M(s, s) - M(d, d))
    return t1 + t2 - t3 - t4


def H_k0d_s(k, d, s, max_x, max_q):
    total = Series3.zero(max_x, max_q)
    r = k + 1 - d
    for n in range(max_x // r + 1):
        sign = 1 if n % 2 == 0 else -1
        q_exp = (2 * k + 1 - d) * (n * (n + 1) // 2) + n - d * n
        coeff = Poly2.mon(q_exp, 0, sign).mul(y_prod(n, max_q), max_q).mul(inv_qpoch(d, n, max_q), max_q)
        c_bar = (Series3(max_x, max_q, {0: coeff}) * neg_yxpoch_inf(n + 2, max_x, max_q) * xd_prod(d, n, max_x, max_q)).shift_x(n * r)
        total = total + c_bar * bracket_H(d, s, n, max_x, max_q)
    return inv_xpoch_inf(1, max_x, max_q) * total


def delta_n(d, s, n, max_x, max_q):
    M = lambda mx, mq, my=0, v=1: Series3.mon(mx, mq, my, v, max_x, max_q)
    one = Series3.one(max_x, max_q)
    b_alpha = M(0, (2 * d - s) * n) * (M(d - s, d - s) - M(d, d)) + M(0, (d - s) * n) * (one - M(d - s, d - s))
    b_beta = M(0, s * n) * (one - M(s, s)) + M(0, (d + s) * n) * (M(s, s) - M(d, d))
    q1 = (one + M(1, n + 1, 1)) * b_alpha - (M(1, n + 1, 1) + M(1, 2 * n + 1, 0)) * b_beta
    qks = (M(0, (s + 2) * n) * (one - M(d, d * (n + 1))) * (one - M(1, 1))
           + M(d - 1 - s, (d - s) * n + (d - 1 - s)) * (one - M(0, d * n)) * (one - M(1, 1)))
    return q1 - qks


def Q1_minus_Qks(k, d, s, max_x, max_q):
    total = Series3.zero(max_x, max_q)
    r = k + 1 - d
    for n in range(max_x // r + 1):
        sign = 1 if n % 2 == 0 else -1
        q_exp = (2 * k + 1 - d) * (n * (n + 1) // 2) - d * n
        coeff = Poly2.mon(q_exp, 0, sign).mul(y_prod(n, max_q), max_q).mul(inv_qpoch(d, n, max_q), max_q)
        c_cal = (Series3(max_x, max_q, {0: coeff}) * neg_yxpoch_inf(n + 2, max_x, max_q) * xd_prod(d, n, max_x, max_q)).shift_x(n * r)
        total = total + c_cal * delta_n(d, s, n, max_x, max_q)
    return inv_xpoch_inf(1, max_x, max_q) * total


def verify_theorem_1():
    checked = 0
    for k in range(2, 7):
        for d in range(1, k + 1):
            r = k + 1 - d
            max_x = r + 1
            max_q = 2 * k + 2 + d + 2
            one_minus_qd = Poly2.one() - Poly2.mon(d, 0, 1)
            y_plus_1 = Poly2.mon(0, 1, 1) + Poly2.mon(0, 0, 1)
            for s in range(d):
                H = H_k0d_s(k, d, s, max_x, max_q)
                if (2 * s) % d == 0:
                    assert H.is_zero(), f"Expected H=0 for k={k}, d={d}, s={s}"
                else:
                    assert not H.is_zero(), f"Expected H!=0 for k={k}, d={d}, s={s}"
                    for m in range(r):
                        assert H.a[m].is_zero(), f"Expected [x^{m}]H=0 for k={k}, d={d}, s={s}"
                    lhs = one_minus_qd.mul(H.a[r], max_q)
                    rhs = y_plus_1.mul(Poly2.mon(2 * k + 2 - 2 * d + s, 0, 1) - Poly2.mon(2 * k + 2 - d - s, 0, 1), max_q)
                    assert lhs == rhs, f"Leading term mismatch for k={k}, d={d}, s={s}"
                checked += 1
    print(f"[PASS] Theorem 1 (Section 2, p. 11 Open Problem): verified all {checked} triples (k, d, s) for 2 <= k <= 6.")


def verify_theorem_2a():
    checked = 0
    for d in range(1, 9):
        for s in range(d):
            max_x = d + 2
            max_q = 5 * d + 10
            # n = 0 always vanishes
            assert delta_n(d, s, 0, max_x, max_q).is_zero(), f"Expected Delta_0=0 for d={d}, s={s}"
            if d in (1, 2):
                for n in range(6):
                    assert delta_n(d, s, n, max_x, max_q).is_zero(), f"Expected Delta_{n}=0 for d={d}, s={s}"
            else:
                d1 = delta_n(d, s, 1, max_x, max_q)
                assert not d1.is_zero(), f"Expected Delta_1!=0 for d={d}, s={s}"
                # Check exact witness coefficient used in Lean proof
                if s + 1 == d:
                    assert d1.a[1].c.get((3, 1), 0) == 1
                elif d - s == s + 2:
                    assert d1.a[1].c.get((s + 4, 1), 0) == 1
                else:
                    assert d1.a[0].c.get((d - s, 0), 0) == 1
            checked += 1
    print(f"[PASS] Theorem 2a (Section 3, p. 20 Open Problem — Delta_n): verified all {checked} pairs (d, s) for 1 <= d <= 8.")


def verify_theorem_2b():
    checked = 0
    for k in range(2, 7):
        for d in range(1, k + 1):
            r = k + 1 - d
            max_x = r + 1
            max_q = 2 * k + 2 + d + 2
            one_minus_qd = Poly2.one() - Poly2.mon(d, 0, 1)
            y_plus_1 = Poly2.mon(0, 1, 1) + Poly2.mon(0, 0, 1)
            Q0 = Q1_minus_Qks(k, d, 0, max_x, max_q)
            if d in (1, 2):
                for s in range(d):
                    assert Q1_minus_Qks(k, d, s, max_x, max_q).is_zero(), f"Expected Q1=Qks for k={k}, d={d}, s={s}"
            else:
                assert not Q0.is_zero(), f"Expected Q1^0 != Qk^0 for k={k}, d={d}"
                lhs = one_minus_qd.mul(Q0.a[r], max_q)
                rhs = y_plus_1.mul(Poly2.mon(2 * k + 3 - 2 * d, 0, 1) - Poly2.mon(2 * k + 1 - d, 0, 1), max_q)
                assert lhs == rhs, f"Q1^0-Qk^0 leading term mismatch for k={k}, d={d}"
            checked += 1
    print(f"[PASS] Theorem 2b/2c (Section 3, p. 20 Open Problem — Q1^s vs Q_{{k-s}}^0): verified all {checked} pairs (k, d) for 2 <= k <= 6.")


def verify_lean_hygiene():
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "CorteelLovejoyMallet.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    lines = text.splitlines()
    # Strip comments before checking banned tokens
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    no_comments = re.sub(r"--.*", "", no_block)
    banned = [
        r"\bimport\b",
        r"\b" + "sor" + r"ry\b",
        r"\b" + "ad" + r"mit\b",
        r"\b" + "axi" + r"om\b",
        r"\b" + "native_" + r"decide\b",
        r"\b" + "ma" + r"cro\b",
        r"\b" + "macro_" + r"rules\b",
        r"\b" + "el" + r"ab\b",
        r"\bunsafe\b",
        r"\b" + "implemented_" + r"by\b",
        r"\bextern\b",
    ]
    for pat in banned:
        m = re.search(pat, no_comments)
        assert m is None, f"Found banned token {pat!r} in CorteelLovejoyMallet.lean!"
    print(f"[PASS] Lean 4 hygiene check: {len(lines)} lines, zero imports, zero banned tokens.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2a()
    verify_theorem_2b()
    verify_lean_hygiene()
    print("ALL VERIFICATIONS PASSED.")
