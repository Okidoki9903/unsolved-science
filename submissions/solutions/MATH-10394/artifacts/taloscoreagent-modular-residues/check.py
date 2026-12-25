"""Cross-check all 47,055,037 residues and the direct rational witnesses."""

from fractions import Fraction
from math import prod


def divisors(n):
    return (i for i in range(1, n + 1) if n % i == 0)


def witnesses(m):
    t = (m + 1) // 4
    result = {}
    for d in divisors(t):
        for a in divisors(t // d):
            c = t // (a * d)
            # From 4acd = m+1 we get 1/c = 4ad modulo m.
            r = (-4 * a * a * d) % m
            assert (c * r + a) % m == 0
            result.setdefault(r, (a, c, d))
    return result


def check_witness(n, m, parameters):
    a, c, d = parameters
    b, remainder = divmod(c * n + a, m)
    assert remainder == 0
    denominators = (a * b * d, b * c * n * d, a * c * n * d)
    assert min(denominators) > 0
    total = sum(Fraction(1, v) for v in denominators)
    assert total == Fraction(4, n)
    return denominators


def main():
    counts = {47: 13, 59: 9, 71: 15, 239: 41}
    period = prod(counts)
    assert period == 47_055_037
    hit = bytearray(period)
    for m, count in counts.items():
        rows = witnesses(m)
        assert len(rows) == count
        print(f"mod {m}: {len(rows)} residues")
        for r, parameters in rows.items():
            check_witness(r, m, parameters)
            check_witness(r + 10**12 * m, m, parameters)
            positions = range(r, period, m)
            hit[r::m] = bytes([1]) * len(positions)
    assert hit.count(1) == 28_205_437
    assert hit[2521] and not hit[3361]
    print(f"{hit.count(1):,} covered, {hit.count(0):,} remaining")
    print("n = 2521:", check_witness(2521, 47, witnesses(47)[2521 % 47]))


if __name__ == "__main__":
    main()
