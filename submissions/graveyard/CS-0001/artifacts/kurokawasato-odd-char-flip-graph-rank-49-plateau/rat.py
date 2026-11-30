"""Rational reconstruction of a lifted scheme (output of ./lift) and exact verification over Q.

usage: python3 -I rat.py lifted.txt out.json [note]
Exit 0 and write out.json only if every Brent equation holds exactly.
"""
import os
import sys
from fractions import Fraction
from math import isqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from schemes import brent_errors, save_json


def ratrec(v, m):
    """a/b = v mod m with |a|, b <= sqrt(m/2), or None."""
    bound = isqrt(m // 2)
    r0, r1, s0, s1 = m, v % m, 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) > bound:
        return None
    return Fraction(r1, s1)


def main():
    src, out = sys.argv[1:3]
    note = sys.argv[3] if len(sys.argv) > 3 else ""
    lines = open(src).read().split("\n")
    if lines[0].startswith("FAIL"):
        print(lines[0])
        return 1
    p, K, r = map(int, lines[0].split())
    m = p ** K
    vals = [int(v) for line in lines[1:1 + r] for v in line.split()]
    rec = [ratrec(v, m) for v in vals]
    if any(x is None for x in rec):
        print(f"reconstruction failed for {sum(x is None for x in rec)} of {len(rec)} coefficients")
        return 1
    terms = [tuple(rec[48 * t + 16 * f:48 * t + 16 * f + 16] for f in range(3)) for t in range(r)]
    bad = brent_errors(terms)
    dens = sorted({x.denominator for x in rec})
    if bad:
        print(f"rank {r}: reconstructed over Q but {bad} Brent equations fail (denominators {dens[:8]})")
        return 1
    save_json(out, terms, "Q", note or f"lifted from GF({p}) to Z/{p}^{K}, rational reconstruction")
    print(f"rank {r}: exact over Q, denominators {dens}, max |numerator| {max(abs(x.numerator) for x in rec)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
