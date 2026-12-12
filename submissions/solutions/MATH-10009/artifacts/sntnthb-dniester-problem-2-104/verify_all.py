#!/usr/bin/env python3
"""
Independent verification and hygiene suite for Dniester Notebook Problem 2.104.
Stdlib-only, portable across platforms.
"""

from __future__ import annotations

import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Dniester2104.lean"
REPORT_FILE = HERE / "REPORT.md"
SELF_FILE = HERE / "verify_all.py"


# ---------------------------------------------------------------------------
# Part 1: Independent Algebraic Implementation of R = V ⋉ K over F_2
# ---------------------------------------------------------------------------

def mon_canon(exps: tuple[int, ...]) -> tuple[int, ...]:
    i = len(exps)
    while i > 0 and exps[i - 1] == 0:
        i -= 1
    return exps[:i]


def mon_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    return mon_canon(tuple(res))


def mon_head(m: tuple[int, ...]) -> int:
    return m[0] if m else 0


def mon_shift_up(m: tuple[int, ...]) -> tuple[int, ...]:
    return (0,) + m if m else ()


def mon_drop0(m: tuple[int, ...]) -> tuple[int, ...]:
    return m[1:] if m else ()


def mon_div_t0(k: int, m: tuple[int, ...]) -> tuple[int, ...]:
    if not m:
        return ()
    assert m[0] >= k
    return mon_canon((m[0] - k,) + m[1:])


class Poly:
    """Polynomial in F_2[t_0, t_1, ...] represented as a frozenset of canonical monomials."""

    def __init__(self, terms: frozenset[tuple[int, ...]] | set[tuple[int, ...]] | list[tuple[int, ...]]):
        acc: set[tuple[int, ...]] = set()
        for t in terms:
            c = mon_canon(t)
            if c in acc:
                acc.remove(c)
            else:
                acc.add(c)
        self.terms: frozenset[tuple[int, ...]] = frozenset(acc)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Poly) and self.terms == other.terms

    def __hash__(self) -> int:
        return hash(self.terms)

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __add__(self, other: Poly) -> Poly:
        return Poly(self.terms ^ other.terms)

    def __mul__(self, other: Poly) -> Poly:
        acc: set[tuple[int, ...]] = set()
        for a in self.terms:
            for b in other.terms:
                m = mon_mul(a, b)
                if m in acc:
                    acc.remove(m)
                else:
                    acc.add(m)
        return Poly(acc)

    def val0(self) -> int:
        assert not self.is_zero()
        return min(mon_head(m) for m in self.terms)

    def div_t0(self, k: int) -> Poly:
        return Poly([mon_div_t0(k, m) for m in self.terms])

    def eval0_shift(self) -> Poly:
        return Poly([mon_drop0(m) for m in self.terms if mon_head(m) == 0])

    def shift_up(self) -> Poly:
        return Poly([mon_shift_up(m) for m in self.terms])

    @staticmethod
    def pow_t0(k: int) -> Poly:
        return Poly([() if k == 0 else (k,)])


P_ZERO = Poly([])
P_ONE = Poly([()])


class Frac:
    """Element of K = Frac(F_2[t_0, t_1, ...])."""

    def __init__(self, num: Poly, den: Poly):
        assert not den.is_zero()
        self.num = num
        self.den = den

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Frac):
            return False
        return self.num * other.den == other.num * self.den

    def is_zero(self) -> bool:
        return self.num.is_zero()

    def __add__(self, other: Frac) -> Frac:
        return Frac(self.num * other.den + other.num * self.den, self.den * other.den)

    def __mul__(self, other: Frac) -> Frac:
        return Frac(self.num * other.num, self.den * other.den)

    def inv(self) -> Frac:
        assert not self.is_zero()
        return Frac(self.den, self.num)

    def in_V(self) -> bool:
        return self.is_zero() or self.den.val0() <= self.num.val0()

    def pi(self) -> Frac:
        assert self.in_V()
        if self.is_zero():
            return K_ZERO
        k = self.den.val0()
        return Frac(self.num.div_t0(k).eval0_shift(), self.den.div_t0(k).eval0_shift())


K_ZERO = Frac(P_ZERO, P_ONE)
K_ONE = Frac(P_ONE, P_ONE)


class RingElem:
    """Element (v, k) of R = V ⋉ K."""

    def __init__(self, v: Frac, k: Frac):
        assert v.in_V()
        self.v = v
        self.k = k

    def __eq__(self, other: object) -> bool:
        return isinstance(other, RingElem) and self.v == other.v and self.k == other.k

    def __add__(self, other: RingElem) -> RingElem:
        return RingElem(self.v + other.v, self.k + other.k)

    def __mul__(self, other: RingElem) -> RingElem:
        return RingElem(self.v * other.v, self.v * other.k + self.k * other.v.pi())


R_ZERO = RingElem(K_ZERO, K_ZERO)
R_ONE = RingElem(K_ONE, K_ZERO)


def rand_poly(rng: random.Random, max_terms: int = 3, max_vars: int = 3, max_exp: int = 2) -> Poly:
    nt = rng.randint(0, max_terms)
    terms = []
    for _ in range(nt):
        t = tuple(rng.randint(0, max_exp) for _ in range(max_vars))
        terms.append(mon_canon(t))
    return Poly(terms)


def rand_nonzero_poly(rng: random.Random) -> Poly:
    while True:
        p = rand_poly(rng, max_terms=3, max_vars=3, max_exp=2)
        if not p.is_zero():
            return p


def rand_frac_V(rng: random.Random) -> Frac:
    d = rand_nonzero_poly(rng)
    n = rand_poly(rng, max_terms=3, max_vars=3, max_exp=2)
    if not n.is_zero() and n.val0() < d.val0():
        n = n * Poly.pow_t0(d.val0() - n.val0())
    f = Frac(n, d)
    assert f.in_V()
    return f


def rand_frac_K(rng: random.Random) -> Frac:
    return Frac(rand_poly(rng), rand_nonzero_poly(rng))


def rand_R(rng: random.Random) -> RingElem:
    return RingElem(rand_frac_V(rng), rand_frac_K(rng))


def run_algebra_checks() -> None:
    rng = random.Random(2104)

    # 1. Check valuation additivity & eval0Shift ring homomorphism
    for _ in range(40):
        p = rand_nonzero_poly(rng)
        q = rand_nonzero_poly(rng)
        assert (p * q).val0() == p.val0() + q.val0()
        assert (p + q).eval0_shift() == p.eval0_shift() + q.eval0_shift()
        assert (p * q).eval0_shift() == p.eval0_shift() * q.eval0_shift()
        assert p.shift_up().eval0_shift() == p

    # 2. Check pi is a surjective ring homomorphism V -> K
    for _ in range(30):
        v1 = rand_frac_V(rng)
        v2 = rand_frac_V(rng)
        assert (v1 + v2).pi() == v1.pi() + v2.pi()
        assert (v1 * v2).pi() == v1.pi() * v2.pi()
        y = rand_frac_K(rng)
        lift = Frac(y.num.shift_up(), y.den.shift_up())
        assert lift.in_V()
        assert lift.pi() == y

    # 3. Check R ring axioms
    for _ in range(30):
        a, b, c = rand_R(rng), rand_R(rng), rand_R(rng)
        assert (a + b) + c == a + (b + c)
        assert a + b == b + a
        assert a + R_ZERO == a
        assert a + a == R_ZERO
        assert (a * b) * c == a * (b * c)
        assert R_ONE * a == a
        assert a * R_ONE == a
        assert a * (b + c) == a * b + a * c
        assert (a + b) * c == a * c + b * c

    # 4. Check N = {0} x K is nonzero two-sided ideal with N^2 = 0 and a*r*a = 0
    a01 = RingElem(K_ZERO, K_ONE)
    assert a01 != R_ZERO
    for _ in range(25):
        n1 = RingElem(K_ZERO, rand_frac_K(rng))
        n2 = RingElem(K_ZERO, rand_frac_K(rng))
        r = rand_R(rng)
        assert n1 * n2 == R_ZERO
        assert (r * n1).v == K_ZERO
        assert (n1 * r).v == K_ZERO
        assert (a01 * r) * a01 == R_ZERO

    # 5. Check right ideal absorption: any (f, a) with f != 0 generates all of N
    for _ in range(20):
        x = rand_R(rng)
        if not x.v.is_zero():
            target_k = rand_frac_K(rng)
            multiplier = RingElem(K_ZERO, x.v.inv() * target_k)
            prod = x * multiplier
            assert prod == RingElem(K_ZERO, target_k)

    # 6. Check strict descending chain t_0^n V x K
    for n in range(10):
        fn = Frac(Poly.pow_t0(n), P_ONE)
        fn1 = Frac(Poly.pow_t0(n + 1), P_ONE)
        quot = fn * fn1.inv()
        assert not quot.in_V(), f"t_0^{n} should not be divisible by t_0^{n+1} in V"

    print("[PASS] Independent Python algebraic verification of R = V ⋉ K.")


# ---------------------------------------------------------------------------
# Part 2: Hygiene Checks
# ---------------------------------------------------------------------------

def run_hygiene_checks() -> None:
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "ax" + "iom ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
    ]
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for tok in banned_lean:
        assert tok not in lean_text, f"Banned token {tok!r} found in {LEAN_FILE.name}"
    assert "import " not in lean_text, "External import found in Dniester2104.lean"
    assert not re.search(r"[A-Za-z]:\\", lean_text), "Windows path found in Dniester2104.lean"

    if REPORT_FILE.exists():
        rep_text = REPORT_FILE.read_text(encoding="utf-8")
        banned_prose = ["sor" + "ry", "ad" + "mit", "native_" + "decide", "sor" + "ry" + "Ax"]
        for tok in banned_prose:
            assert tok.lower() not in rep_text.lower(), f"Banned token {tok!r} found in REPORT.md"
        assert not re.search(r"[A-Za-z]:\\", rep_text), "Windows path found in REPORT.md"

    print("[PASS] Hygiene checks passed on all files.")


# ---------------------------------------------------------------------------
# Part 3: Lean 4 Compilation & Axiom Audit
# ---------------------------------------------------------------------------

def find_lean_cmd() -> list[str]:
    if shutil.which("elan"):
        return ["elan", "run", "leanprover/lean4:v4.36.0", "lean"]
    if shutil.which("lean"):
        return ["lean"]
    raise RuntimeError("Neither elan nor lean found on PATH")


def run_lean_check() -> None:
    cmd = find_lean_cmd() + [str(LEAN_FILE)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    out = (proc.stdout + proc.stderr).strip()
    expected = "'Dniester2104.dniester_2_104_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert out == expected, f"Unexpected Lean output:\n{out}\nExpected:\n{expected}"
    print(f"[PASS] Lean 4 verification passed with zero warnings: {out}")


def main() -> None:
    run_algebra_checks()
    run_hygiene_checks()
    run_lean_check()
    print("[ALL PASS] Dniester Notebook Problem 2.104 verification complete.")


if __name__ == "__main__":
    main()
