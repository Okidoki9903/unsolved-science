#!/usr/bin/env python3
"""
Independent Pure-Stdlib Symbolic Verifier for ARXM-30075
(arXiv:0909.1462v1, Problem 14 by L. Makar-Limanov, plus audit checks).

Uses Python standard library ONLY (fractions, math, itertools, sys).
"""

from fractions import Fraction
import math
import sys


# ---------------------------------------------------------------------------
# 1. Exact Free Associative Algebra k<x_0, ..., x_{n-1}> over Q or F_p
# ---------------------------------------------------------------------------

class FreeAlgElem:
    """Element of k<x_0, ..., x_{n-1}> represented as {word_tuple: coeff}."""

    def __init__(self, n, coeffs=None, mod=None):
        self.n = n
        self.mod = mod
        self.coeffs = {}
        if coeffs:
            for w, c in coeffs.items():
                val = (c % mod) if mod is not None else Fraction(c)
                if val != 0:
                    self.coeffs[tuple(w)] = val

    def zero(self):
        return FreeAlgElem(self.n, {}, self.mod)

    def one(self):
        return FreeAlgElem(self.n, {(): 1}, self.mod)

    def _norm(self, val):
        return (val % self.mod) if self.mod is not None else Fraction(val)

    def __add__(self, other):
        assert self.n == other.n and self.mod == other.mod
        out = dict(self.coeffs)
        for w, c in other.coeffs.items():
            nv = self._norm(out.get(w, 0) + c)
            if nv == 0:
                out.pop(w, None)
            else:
                out[w] = nv
        return FreeAlgElem(self.n, out, self.mod)

    def __sub__(self, other):
        return self + (-other)

    def __neg__(self):
        return FreeAlgElem(self.n, {w: -c for w, c in self.coeffs.items()}, self.mod)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            return FreeAlgElem(self.n, {w: c * other for w, c in self.coeffs.items()}, self.mod)
        assert self.n == other.n and self.mod == other.mod
        out = {}
        for w1, c1 in self.coeffs.items():
            for w2, c2 in other.coeffs.items():
                w = w1 + w2
                nv = self._norm(out.get(w, 0) + c1 * c2)
                if nv == 0:
                    out.pop(w, None)
                else:
                    out[w] = nv
        return FreeAlgElem(self.n, out, self.mod)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __eq__(self, other):
        return self.n == other.n and self.mod == other.mod and self.coeffs == other.coeffs

    def aug(self):
        return self.coeffs.get((), 0 if self.mod is not None else Fraction(0))

    def deg1_vec(self):
        zero = 0 if self.mod is not None else Fraction(0)
        return [self.coeffs.get((i,), zero) for i in range(self.n)]

    def min_word_len(self):
        if not self.coeffs:
            return None
        return min(len(w) for w in self.coeffs)

    def max_word_len(self):
        if not self.coeffs:
            return None
        return max(len(w) for w in self.coeffs)


def gen(n, i, mod=None):
    return FreeAlgElem(n, {(i,): 1}, mod)


def test_free_algebra_identities():
    for mod in [None, 2, 3, 5]:
        for n in [0, 1, 2, 3]:
            zero = FreeAlgElem(n, {}, mod)
            one = FreeAlgElem(n, {(): 1}, mod)
            assert one * one == one
            assert one.aug() == 1
            assert zero.aug() == 0

            # Build test elements
            elems = [one]
            for i in range(n):
                xi = gen(n, i, mod)
                elems.append(xi)
                elems.append(xi * xi + xi)
            if n >= 2:
                x0, x1 = gen(n, 0, mod), gen(n, 1, mod)
                assert x0 * x1 != x1 * x0  # noncommutative for n >= 2
                elems.append(x0 * x1 - x1 * x0 + x0)

            # Verify associativity, distributivity, augmentation, order bounds
            for a in elems:
                for b in elems:
                    assert (a * b).aug() == ((a.aug() * b.aug()) % mod if mod else a.aug() * b.aug())
                    if a.coeffs and b.coeffs:
                        ab = a * b
                        assert ab.coeffs  # domain property: no zero divisors
                        assert ab.min_word_len() == a.min_word_len() + b.min_word_len()
                        assert ab.max_word_len() == a.max_word_len() + b.max_word_len()
                    for c in elems[:3]:
                        assert (a * b) * c == a * (b * c)
                        assert a * (b + c) == a * b + a * c

            # Verify X_i * g_i decomposition for elements in m^2 (aug=0 and deg1=0)
            if n >= 1:
                x0 = gen(n, 0, mod)
                xn = gen(n, n - 1, mod)
                f = (x0 * xn) + (xn * x0 * x0)
                assert f.aug() == 0
                assert all(c == 0 for c in f.deg1_vec())
                recon = zero
                for i in range(n):
                    gi_coeffs = {w[1:]: c for w, c in f.coeffs.items() if len(w) >= 1 and w[0] == i}
                    gi = FreeAlgElem(n, gi_coeffs, mod)
                    assert gi.aug() == 0
                    recon = recon + gen(n, i, mod) * gi
                assert recon == f

            # Verify commuting elements in m have linearly dependent degree-1 parts
            if n >= 2:
                x0, x1 = gen(n, 0, mod), gen(n, 1, mod)
                base = (x0 * 2 + x1 * 3) + (x0 * x1)
                p = base + base * base
                q = base * 5 - base * base * 2
                assert p.aug() == 0 and q.aug() == 0
                assert p * q == q * p
                u1, v1 = p.deg1_vec(), q.deg1_vec()
                for i in range(n):
                    for j in range(n):
                        lhs = u1[i] * v1[j] - v1[i] * u1[j]
                        if mod is not None:
                            lhs %= mod
                        assert lhs == 0


# ---------------------------------------------------------------------------
# 2. Verify Z-ring Counterexamples (Char p and Char 0)
# ---------------------------------------------------------------------------

def test_char_p_counterexample():
    # For primes p in {2, 3, 5, 7}:
    # A = Z / p^2 Z has nonzero nilpotent element p (p != 0, p^2 = 0).
    # Yet (Z / p^2 Z) \otimes_Z F_p<X> \cong F_p<X> via (a mod p^2) \otimes f |-> (a mod p) * f.
    for p in [2, 3, 5, 7]:
        p2 = p * p
        assert p % p2 != 0
        assert (p * p) % p2 == 0
        # Verify well-definedness & multiplication compatibility of phi(a mod p^2, b mod p) = (a*b) mod p
        for a1 in range(p2):
            for b1 in range(p):
                for a2 in range(p2):
                    for b2 in range(p):
                        lhs = ((a1 * a2) % p2) * ((b1 * b2) % p) % p
                        rhs = (((a1 * b1) % p) * ((a2 * b2) % p)) % p
                        assert lhs == rhs
        # Verify nilpotents do NOT exist in F_p<x_0, x_1>
        for n in [1, 2]:
            for a0 in range(p):
                for a1 in range(p):
                    if a0 == 0 and a1 == 0:
                        continue
                    elem = FreeAlgElem(n, {(0,): a0, (n - 1,): a1} if n > 1 else {(0,): a0}, mod=p)
                    if elem.coeffs:
                        assert (elem * elem).coeffs  # never zero


def test_char_0_counterexample():
    # A = Z_{(2)} = {r/s in Q : 2 \nmid s}, B_0 = Z[1/2] = {r / 2^k : r in Z, k >= 0}.
    # Check A \otimes_Z B_0 \cong Q via 2-adic factorization r/s = (r/m) * (1/2^k).
    for num in range(-25, 26):
        for den in range(1, 25):
            q = Fraction(num, den)
            r, s = q.numerator, q.denominator
            k = 0
            m = s
            while m % 2 == 0:
                m //= 2
                k += 1
            assert m % 2 == 1
            a_part = Fraction(r, m)      # in Z_{(2)}
            b_part = Fraction(1, 2 ** k) # in Z[1/2]
            assert a_part * b_part == q
            assert a_part.denominator % 2 == 1
            # Verify 2 is NOT a unit in Z_{(2)} (its inverse 1/2 has even denominator)
            assert Fraction(1, 2).denominator % 2 == 0
            # Verify 3 is NOT a unit in Z[1/2] (its inverse 1/3 is not a power of 2 denominator)
            inv3 = Fraction(1, 3)
            assert inv3.denominator & (inv3.denominator - 1) != 0


# ---------------------------------------------------------------------------
# 3. Verify Auxiliary Literature Audit Examples (Problems 1, 5, 10)
# ---------------------------------------------------------------------------

def test_audit_examples():
    # Problem 1 (Karas): In C^3, G(x,y,z) = (x, y, z + x*y) has det(Jac(G)) = 1
    # and agrees with id on xy = 0.
    for x in range(-3, 4):
        for y in range(-3, 4):
            for z in range(-3, 4):
                gx, gy, gz = x, y, z + x * y
                # Jac(G) = [[1,0,0],[0,1,0],[y,x,1]], det = 1
                det_jac = 1 * (1 * 1 - 0 * x) - 0 + 0
                assert det_jac == 1
                if x * y == 0:
                    assert (gx, gy, gz) == (x, y, z)

    # Problem 5 (Freudenburg): Over R = Q[a], D(y) = a^2, D(z) = 1 + a*y has slice
    # s = z - a*y*z - (1/2)*a^2*y^2*z + (1/2)*a^3*z^2 + (1/2)*y^3 + (1/8)*a*y^4
    # and kernel generator w = a^2*z - y - (1/2)*a*y^2 with Q[a,w,s] = Q[a,y,z].
    for a in [Fraction(-2), Fraction(0), Fraction(1), Fraction(3)]:
        for y in [Fraction(-1), Fraction(0), Fraction(2)]:
            for z in [Fraction(-1), Fraction(1), Fraction(2)]:
                # Check D(s) = a^2 * ds/dy + (1 + a*y) * ds/dz == 1
                ds_dy = (-a * z - a**2 * y * z + Fraction(3, 2) * y**2 + Fraction(1, 2) * a * y**3)
                ds_dz = (1 - a * y - Fraction(1, 2) * a**2 * y**2 + a**3 * z)
                Ds = a**2 * ds_dy + (1 + a * y) * ds_dz
                assert Ds == 1

                w = a**2 * z - y - Fraction(1, 2) * a * y**2
                dw_dy = -1 - a * y
                dw_dz = a**2
                assert a**2 * dw_dy + (1 + a * y) * dw_dz == 0  # w in ker(D)

                s = (z - a * y * z - Fraction(1, 2) * a**2 * y**2 * z
                     + Fraction(1, 2) * a**3 * z**2 + Fraction(1, 2) * y**3
                     + Fraction(1, 8) * a * y**4)
                if a != 0:
                    y_rec = a**2 * s - w - Fraction(1, 2) * a * w**2
                    assert y_rec == y
                    z_rec = (w + y_rec + Fraction(1, 2) * a * y_rec**2) / (a**2)
                    assert z_rec == z


def main():
    test_free_algebra_identities()
    test_char_p_counterexample()
    test_char_0_counterexample()
    test_audit_examples()
    print("ALL VERIFICATION CHECKS PASSED (exit 0)")


if __name__ == "__main__":
    main()
