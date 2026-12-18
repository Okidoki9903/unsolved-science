"""Exact coverage of integer orders by additive caps with square multipliers."""

from fractions import Fraction
from math import isqrt, prod


def primes(bound):
    return [p for p in range(11, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def offsets(modulus, near):
    k = (modulus - 1) // 6
    return range(near, (k - 1) // 7 + 1, 4)


def count(modulus, near):
    return (modulus + (119 if near else 161)) // 168


def escape(prime_menu, near):
    return prod((Fraction(p*p-count(p*p, near), p*p) for p in prime_menu),
                start=Fraction(1))


def verify_small_period():
    mods = (11**2, 13**2)
    period = prod(mods)
    for residue in range(4):
        near = residue // 2
        permitted = [{((t-1)//6 + 2*b) % t for b in offsets(t, near)}
                     for t in mods]
        missed = sum(all((4*j+residue) % t not in target
                         for t, target in zip(mods, permitted))
                     for j in range(period))
        assert Fraction(missed, period) == escape((11, 13), near)
        print(f"residue {residue}: {missed}/{period} escaped")


def verify_graph_orders():
    limit = 100_000
    mods = [p*p for p in primes(47)]
    images = set()
    for near in (0, 1):
        for t in mods:
            k = (t-1)//6
            for b in offsets(t, near):
                for n in range(4, (limit-k-2*b)//t+1):
                    if n % 4 in (0, 1):
                        order = t*n+k+2*b
                        assert (order % 4)//2 == near
                        images.add(order)
    tested = set()
    for order in range(1, limit+1):
        for t in mods:
            k = (t-1)//6
            # As 0 <= 2*b < t, division recovers (n,2*b) uniquely.
            n, twice_b = divmod(order-k, t)
            if n >= 4 and n % 4 in (0, 1) and twice_b % 2 == 0:
                if twice_b//2 in offsets(t, (order % 4)//2):
                    tested.add(order)
                    break
    assert images == tested
    print(f"{len(images)} orders <= {limit} by both methods (p <= 47)")


if __name__ == "__main__":
    for bound in (47, 100, 1000, 10000):
        menu = primes(bound)
        for p in menu:
            t = p*p
            assert t % 24 == 1
            for near in (0, 1):
                assert len(offsets(t, near)) == count(t, near)
                assert count(t, near)*192 >= t
        e0, e1 = (escape(menu, near) for near in (0, 1))
        print(f"p <= {bound}, {len(menu)} moduli: covered"
              f" {float(1-e0):.12f}, {float(1-e1):.12f},"
              f" mean {float(1-(e0+e1)/2):.12f}")
    verify_small_period()
    verify_graph_orders()
