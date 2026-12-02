#!/usr/bin/env python3
"""Check the two distinct extensions in Hirschfeld–Thas §4.10(e)."""
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd
from operator import xor

MODULUS = 0b100101
H = 5
M = 2
Q = 1 << H
PARAMETERS = (None, *range(Q))
TRANSFORM_COLUMNS = (
    (31, 0, 0, 0),
    (17, 11, 8, 26),
    (15, 10, 9, 31),
    (0, 0, 0, 4),
)
COMMON_PARAMETERS = ((None, None), (0, 0), (1, 1), (2, 2), (5, 7), (31, 15))


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def poly_remainder(a, modulus):
    """Binary-polynomial remainder, with least significant bit constant."""
    while a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


def field_product(a, b):
    """Multiply binary polynomials before reducing."""
    raw = reduce(xor, (a << j for j in range(H) if (b >> j) & 1), 0)
    return poly_remainder(raw, MODULUS)


MULT = tuple(tuple(field_product(a, b) for b in range(Q)) for a in range(Q))
DET_PERMUTATIONS = tuple(permutations(range(4)))


def field_power(a, exponent):
    value = 1
    for _ in range(exponent):
        value = MULT[value][a]
    return value


def determinant(columns):
    """The Leibniz signs are all one in characteristic two."""
    a, b, c, d = columns
    result = 0
    for i, j, k, ell in DET_PERMUTATIONS:
        result ^= MULT[MULT[MULT[a[i]][b[j]]][c[k]]][d[ell]]
    return result


def projective_point(t):
    if t is None:
        return (1, 0, 0, 0)
    e = 1 << M
    return field_power(t, e + 1), field_power(t, e), t, 1


def projective_normalize(v):
    pivot = next(a for a in v if a != 0)
    inverse = field_power(pivot, Q - 2)
    require(MULT[pivot][inverse] == 1, "Invalid field inverse")
    return tuple(MULT[inverse][a] for a in v)


def transform(v):
    return tuple(
        reduce(xor, (MULT[entry][coefficient] for entry, coefficient in zip(row, v)), 0)
        for row in zip(*TRANSFORM_COLUMNS)
    )


def check_arc(points):
    require(len(points) == Q + 1, "Wrong arc size")
    require(len(set(points)) == Q + 1, "Repeated projective point")
    total = 0
    for four in combinations(points, 4):
        require(determinant(four) != 0, f"Four coplanar points: {four}")
        total += 1
    return total


def main():
    require(MODULUS.bit_length() == H + 1, "Wrong field degree")
    for degree in range(1, H // 2 + 1):
        for monic in range(1 << degree, 1 << (degree + 1)):
            require(poly_remainder(MODULUS, monic) != 0, "Field modulus reducible")
    require(H > 2 and gcd(M, H) == 1, "Exponent not allowed in the source")
    det_transform = determinant(TRANSFORM_COLUMNS)
    require(det_transform != 0, "Singular projective transform")

    first = {t: projective_normalize(projective_point(t)) for t in PARAMETERS}
    second = {t: projective_normalize(transform(projective_point(t))) for t in PARAMETERS}
    first_minors = check_arc(tuple(first.values()))
    second_minors = check_arc(tuple(second.values()))
    pairs = tuple((s, t) for s, t in product(PARAMETERS, repeat=2) if second[s] == first[t])
    require(pairs == COMMON_PARAMETERS, f"Unexpected common-point parameters: {pairs}")
    common = {first[t] for _, t in pairs}
    require(len(common) == 6, "Wrong intersection size")
    require(set(first.values()) != set(second.values()), "Extensions are equal")
    require(all(determinant(four) != 0 for four in combinations(common, 4)),
            "Intersection is not a six-arc")

    print(f"q={Q}, h={H}, m={M}, exponent e={1 << M}, det(U)={det_transform}")
    print(f"Both 33-arcs verified: {first_minors} and {second_minors} nonzero four-point minors")
    print("Shared parameters (transformed, original):", pairs)
    print("The common six-arc has two distinct extensions of the same printed type.")


if __name__ == "__main__":
    main()
