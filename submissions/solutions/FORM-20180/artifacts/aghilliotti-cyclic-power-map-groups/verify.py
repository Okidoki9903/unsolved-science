#!/usr/bin/env python3
"""Verify the cyclic MA-group formula by exact finite tests."""

from itertools import product
from math import gcd, lcm, prod


def units(n):
    return [u for u in range(n) if gcd(u, n) == 1]


def equivariant(table, n, automorphisms):
    return all(table[u * x % n] == u * table[x] % n for u in automorphisms for x in range(n))


def check(n):
    automorphisms = units(n)
    expected_orders = {}
    for d in range(1, n + 1):
        if n % d:
            continue
        representative = n // d % n
        orbit = {u * representative % n for u in automorphisms}
        stabilizer = [u for u in automorphisms if u * representative % n == representative]
        fixed = [y for y in range(n) if all(u * y % n == y for u in stabilizer)]
        expected_orders[d] = lcm(d, gcd(n, 2))
        generator = n // expected_orders[d]
        assert orbit == {x for x in range(n) if n // gcd(n, x) == d}
        assert fixed == list(range(0, n, generator))
        assigned = {}
        for u in automorphisms:
            x, y = u * representative % n, u * generator % n
            assert assigned.setdefault(x, y) == y
        table = [assigned.get(x, 0) for x in range(n)]
        assert equivariant(table, n, automorphisms)
    if n <= 6:
        actual = sum(equivariant(table, n, automorphisms) for table in product(range(n), repeat=n))
        assert actual == prod(expected_orders.values())
    return prod(expected_orders.values())


if __name__ == "__main__":
    sizes = {n: check(n) for n in range(1, 61)}
    assert sizes[15] == 225
    print("Verified every map through order 6 and all cyclic orbit factors through order 60.")
