#!/usr/bin/env python3
"""Exact arithmetic for the coprime power-subgroup counterexample."""

from functools import partial
from itertools import product

F = range(7)
SIGN = (1, 6)
PHASE = (1, 2, 4)
AB_ID = (0, 0, 0, 0)


def abelian_product(a, b, *, parallel):
    x, y, i, j = a
    u, v, k, ell = b
    if parallel:
        first, second = SIGN[i] * PHASE[j], 1
    else:
        first, second = SIGN[i], PHASE[j]
    return ((x + first * u) % 7, (y + second * v) % 7,
            (i + k) % 2, (j + ell) % 3)


def power(multiply, identity, element, exponent):
    out = identity
    for _ in range(exponent):
        out = multiply(out, element)
    return out


def check_power_sets(multiply, identity, elements):
    squares = {power(multiply, identity, a, 2) for a in elements}
    cubes = {power(multiply, identity, a, 3) for a in elements}
    assert squares == {a for a in elements if a[-2] == 0}
    assert cubes == {a for a in elements if a[-1] == 0}
    return squares, cubes


def check_first():
    parallel = partial(abelian_product, parallel=True)
    transverse = partial(abelian_product, parallel=False)
    group = set(product(F, F, range(2), range(3)))
    assert len(group) == 294
    square_g, cube_g = check_power_sets(parallel, AB_ID, group)
    square_h, cube_h = check_power_sets(transverse, AB_ID, group)

    def swap(a):
        x, y, i, j = a
        return y, x, i, j

    assert {swap(a) for a in square_g} == square_h
    assert all(swap(parallel(a, b)) == transverse(swap(a), swap(b))
               for a, b in product(square_g, repeat=2))
    assert cube_g == cube_h
    assert all(parallel(a, b) == transverse(a, b)
               for a, b in product(cube_g, repeat=2))

    centers = [
        {a for a in group if all(m(a, b) == m(b, a) for b in group)}
        for m in (parallel, transverse)
    ]
    assert centers[0] == {(0, y, 0, 0) for y in F} and centers[1] == {AB_ID}
    print("Conjecture 1: both groups have order 294; center orders 7 and 1.")


if __name__ == "__main__":
    check_first()
