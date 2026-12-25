"""Replay finite checks for the Shellsort preprocessing note. Python 3, stdlib only."""

import json
from fractions import Fraction
from itertools import permutations
from math import ceil, isqrt


D = ceil(8 * Fraction((30 * 2**34 + 2) * 100, 23))


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def verify_displacement():
    checked = 0
    tight = 0
    for n in range(2, 9):
        for array in permutations(range(n)):
            distance = max(
                (j - i for i in range(n) for j in range(i + 1, n)
                 if array[i] > array[j]),
                default=0,
            )
            displacement = max(abs(rank - i) for i, rank in enumerate(array))
            assert displacement <= distance
            assert sum((rank - i) ** 2 for i, rank in enumerate(array)) <= n * distance**2
            checked += 1
            tight += displacement == distance
    return {"permutations": checked, "tight_max_displacement": tight}


def representation_count(distance, a, b):
    first_k = max(1, ceil_div(distance - b, 2 * b))
    last_k = (distance - a) // (2 * a)
    total = 0
    for k in range(first_k, last_k + 1):
        low = max(a, ceil_div(distance - k * b, k + 1))
        high = min(b, (distance - k * a) // (k + 1))
        first = low + (distance - low) % k
        if first <= high:
            total += 1 + (high - first) // k
    return total


def verify_representations():
    for a in range(2, 11):
        for b in range(a, a + 5):
            for d in range(1, 100):
                by_pair = sum(
                    d > g and (d - g) % (h + g) == 0
                    for h in range(a, b + 1)
                    for g in range(a, b + 1)
                )
                assert representation_count(d, a, b) == by_pair
    minimum = None
    checked = 0
    for s in (2**29, 2**30, 2**32):
        low = 2**17 * s
        upper_last = isqrt(64 * s**3 - 1)
        w = s // 16
        for t in range(8):
            a = s + t * w
            b = a + w - 1
            for d in (low, low + 1, (low + upper_last) // 2, upper_last - 1, upper_last):
                count = representation_count(d, a, b)
                relative_count = Fraction(2 * b * count, w * w)
                assert relative_count >= Fraction(99, 100)
                minimum = relative_count if minimum is None else min(minimum, relative_count)
                checked += 1
    return {
        "first_scale_with_nonempty_intermediate_range": 2**29,
        "direct_pair_cross_checks": 9 * 5 * 99,
        "large_scale_distance_interval_pairs": checked,
        "minimum_count_over_w_squared_div_2b": round(float(minimum), 9),
    }


def budgets(n):
    s = 1 << ((n // 4).bit_length() - 1)
    old_trials = new_trials = score_passes = bernstein_batches = 0
    # All counts are coefficients of the common factor ceil(log2(4*n/delta)).
    while s >= 64:
        r = Fraction(min(n * n, 64 * s**3), s * s)
        old = ceil(Fraction(n, s) ** 4)
        local_hoeffding = ceil(r * r)
        bernstein = ceil(2 * (D + 1) * r)
        new = min(local_hoeffding, bernstein)
        assert 0 < new <= old
        old_trials += 8 * old
        new_trials += 8 * new
        score_passes += (s // 2) * new
        bernstein_batches += 8 * (bernstein < local_hoeffding)
        s //= 2
    return {
        "n": n,
        "paper_test_permutations": old_trials,
        "revised_test_permutations": new_trials,
        "revised_candidate_pass_evaluations": score_passes,
        "batches_using_strictly_smaller_bernstein_bound": bernstein_batches,
    }


def main():
    assert Fraction(77, 100) ** 8 < Fraction(1, 8)
    assert D >= 64
    assert D >= 8 * Fraction((30 * 2**34 + 2) * 100, 23)
    assert (2**17 * 2**28) ** 2 == 64 * (2**28) ** 3
    assert (2**17 * 2**29) ** 2 < 64 * (2**29) ** 3
    results = {
        "induction_constant": D,
        "displacement": verify_displacement(),
        "representations": verify_representations(),
        "budgets": [budgets(2**power) for power in (8, 16, 24, 32, 48, 64, 80)],
    }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
