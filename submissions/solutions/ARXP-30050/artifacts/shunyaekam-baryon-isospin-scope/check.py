"""Exact Gaussian-integer controls for determinant pairing."""
from fractions import Fraction


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def conjugate(value):
    a, b = value
    return a, -b


determinants = [(1, 0), (2, 1), (2, -1)]
baryon = [multiply(value, value) for value in determinants]
isospin = [multiply(value, conjugate(value)) for value in determinants]
phase_quenched = [(a*a + b*b, 0) for a, b in determinants]
assert isospin == phase_quenched
assert tuple(map(sum, zip(*baryon))) == (7, 0)
assert tuple(map(sum, zip(*isospin))) == (11, 0)
assert Fraction(1, sum(a for a, _ in baryon)) != Fraction(1, sum(a for a, _ in isospin))
assert multiply((2, 1), conjugate((1, 1))) == (3, -1)
print("PASS: exact matched control, distinct baryon observable, unequal-mass caveat.")
