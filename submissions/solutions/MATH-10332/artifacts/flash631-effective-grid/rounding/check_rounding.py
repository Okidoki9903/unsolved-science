"""Exact small controls for the balanced height rounding argument."""

from fractions import Fraction as Q
from itertools import product


def terms(a, k):
    return [(i, i + k) for i in range(len(a)) if 0 <= i + k < len(a)]


def overlap(a, k):
    return sum(a[i] * (1 - a[j]) for i, j in terms(a, k))


def check_profile(a, q):
    n = len(a) // 2
    assert sum(a) == n
    k_values = range(1 - 2 * n, 2 * n)
    initial = [overlap(a, k) for k in k_values]
    floors = [int(q * x) for x in a]
    r = [q * x - low for x, low in zip(a, floors)]
    active = [i for i, x in enumerate(r) if x]
    R = int(sum(r))
    assert sum(r) == R
    variance = sum(x * (1 - x) for x in r)
    expected = [Q(0)] * len(k_values)
    total = Q(0)
    expected_squared_error = Q(0)
    balance_signs = set()

    for choices in product((0, 1), repeat=len(active)):
        bits = [0] * len(a)
        probability = Q(1)
        for i, bit in zip(active, choices):
            bits[i] = bit
            probability *= r[i] if bit else 1 - r[i]
        y = [Q(low + bit, q) for low, bit in zip(floors, bits)]
        raw = [overlap(y, k) for k in k_values]
        for j, count in enumerate(raw):
            expected[j] += probability * count
        total += probability
        excess = sum(bits) - R
        expected_squared_error += probability * excess**2
        balance_signs.add((excess > 0) - (excess < 0))
        if excess:
            candidates = [i for i in active if bits[i] == (excess > 0)]
            assert len(candidates) >= abs(excess)
            for i in candidates[: abs(excess)]:
                bits[i] = 1 - bits[i]
        z = [Q(low + bit, q) for low, bit in zip(floors, bits)]
        assert sum(z) == n and all(0 <= x <= 1 for x in z)
        d = [bit - x for bit, x in zip(bits, r)]
        for j, k in enumerate(k_values):
            fixed = overlap(z, k)
            assert abs(fixed - raw[j]) <= Q(abs(excess), q)
            linear = sum(d[i] * (1 - a[h]) - a[i] * d[h] for i, h in terms(a, k))
            quadratic = sum(d[i] * d[h] for i, h in terms(a, k))
            assert fixed - initial[j] == linear / q - quadratic / q**2

    assert total == 1 and expected_squared_error == variance
    assert balance_signs == ({-1, 0, 1} if active else {0})
    for j, k in enumerate(k_values):
        expected_count = initial[j] - (variance / q**2 if k == 0 else 0)
        assert expected[j] == expected_count
    return 2 ** len(active)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so every control is checked.")
    cases = [
        ([Q(0), Q(1)], 1),
        ([Q(1, 3), Q(2, 3)], 2),
        ([Q(1), Q(2, 5), Q(3, 5), Q(0)], 3),
        ([Q(t, 10) for t in (1, 3, 7, 9, 4, 6)], 3),
        ([Q(t, 20) for t in (3, 6, 6, 17, 19, 9)], 4),
        ([Q(t, 15) for t in (1, 8, 13, 5, 7, 10, 14, 2)], 2),
    ]
    outcomes = sum(check_profile(a, q) for a, q in cases)
    for q in range(2, 121, 3):
        best = min(
            max(overlap([Q(j, q), 1 - Q(j, q)], k) for k in (-1, 0, 1))
            for j in range(q + 1)
        )
        assert best - Q(4, 9) == Q(2 * (q - 1), 9 * q**2)
    print(f"{len(cases)} profiles, {outcomes} exact rounding outcomes, 40 one-order minima passed.")


if __name__ == "__main__":
    main()
