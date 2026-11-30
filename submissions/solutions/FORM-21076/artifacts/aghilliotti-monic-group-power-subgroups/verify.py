#!/usr/bin/env python3
"""Exact arithmetic for the two monic-group counterexamples."""

from functools import partial
from itertools import product

F = range(7)
SIGN = (1, 6)
PHASE = (1, 2, 4)
AB_ID = (0, 0, 0, 0)
HEIS_ID = (0, 0, 0, 0, 0)


def abelian_product(a, b, *, parallel):
    x, y, i, j = a
    u, v, k, ell = b
    if parallel:
        first, second = SIGN[i] * PHASE[j], 1
    else:
        first, second = SIGN[i], PHASE[j]
    return ((x + first * u) % 7, (y + second * v) % 7,
            (i + k) % 2, (j + ell) % 3)


def heisenberg_product(a, b):
    x, y, z, i, j = a
    u, v, w, k, ell = b
    first, second = SIGN[i], PHASE[j]
    return ((x + first * u) % 7, (y + second * v) % 7,
            (z + first * second * w + x * second * v) % 7,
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


def closure(multiply, identity, generators):
    reached = {identity}
    stack = [identity]
    while stack:
        a = stack.pop()
        for g in generators:
            b = multiply(a, g)
            if b not in reached:
                reached.add(b)
                stack.append(b)
    return reached


def derived(multiply, identity, generators, order):
    def inverse(a):
        return power(multiply, identity, a, order - 1)

    inv = {g: inverse(g) for g in generators}

    def commutator(a, b):
        return multiply(multiply(multiply(a, b), inv[a]), inv[b])

    # Normal closure of pairwise commutators of the generators.
    seeds = {commutator(a, b) for a, b in product(generators, repeat=2)}
    work = list(seeds)
    while work:
        a = work.pop()
        for g in generators:
            conjugate = multiply(multiply(g, a), inv[g])
            if conjugate not in seeds:
                seeds.add(conjugate)
                work.append(conjugate)
    return closure(multiply, identity, seeds)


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


def check_second():
    multiply, identity = heisenberg_product, HEIS_ID
    group = set(product(F, F, F, range(2), range(3)))
    assert len(group) == 2058
    squares, cubes = check_power_sets(multiply, identity, group)

    x = (1, 0, 0, 0, 0)
    y = (0, 1, 0, 0, 0)
    a = (0, 0, 0, 1, 0)
    b = (0, 0, 0, 0, 1)
    for expected, gens in ((group, (x, y, a, b)), (squares, (x, y, b)), (cubes, (x, y, a))):
        assert closure(multiply, identity, gens) == expected
        first_derived = derived(multiply, identity, gens, len(expected))
        is_abelian = all(multiply(v, w) == multiply(w, v)
                        for v, w in product(first_derived, repeat=2))
        if expected == group:
            assert len(first_derived) == 343 and not is_abelian
        else:
            assert len(first_derived) == 49 and is_abelian
    print("Conjecture 2: order 2058 group has nonabelian derived group; both power subgroups are metabelian.")


if __name__ == "__main__":
    check_first()
    check_second()
