"""Exact finite checks for the radial collision equation and the maximum-shape gap."""

from fractions import Fraction
from math import comb
import json

from check import harmonic
from fourier_check import child_hist, moment


Q = Fraction
ORDERS = (1, 2, 3, 5)
LAST_SIZE = 10


def kernel_checks():
    degrees = 24
    maximum_difference = 8
    truncated_comparisons = positive_differences = 0
    for s in ORDERS:
        full = [harmonic(k + 1) ** (-s) for k in range(degrees + maximum_difference + 1)]
        previous = None
        for endpoint in (Q(1, 2), Q(3, 4), Q(7, 8), Q(1)):
            weights = []
            for k in range(len(full)):
                # The integral of (1-x**k)*x/(1-x) from 0 to the endpoint.
                integral = sum((endpoint**(j + 1) / (j + 1) for j in range(1, k + 1)), Q(0))
                weights.append((1 + integral) ** (-s))
            assert weights[0] == 1
            if previous is not None:
                for k in range(1, len(weights)):
                    assert previous[k] > weights[k] >= full[k]
                    truncated_comparisons += 1
            if endpoint == 1:
                assert weights == full
            previous = weights
            row = weights
            for order in range(1, maximum_difference + 1):
                row = [u - v for u, v in zip(row, row[1:])]
                for k in range(degrees + 1):
                    alternate = sum((-1)**j * comb(order, j) * weights[k + j]
                                    for j in range(order + 1))
                    assert row[k] == alternate > 0
                    positive_differences += 1
    return {"largest_moment_index": degrees + maximum_difference,
            "largest_forward_difference_order": maximum_difference,
            "strict_signed_difference_checks": positive_differences,
            "strict_monotonicity_checks_in_truncation_endpoint": truncated_comparisons}


def tree_checks():
    counts = {"radial_coefficient_checks": 0, "nonzero_diagonal_checks": 0,
              "maximum_shape_split_bounds": 0, "finite_tilt_bounds": 0,
              "strict_finite_tilt_bounds": 0, "prefix_barriers_with_later_sizes": 0,
              "prefix_barriers_inapplicable": 0, "plane_shapes_through_cutoff": 0}
    for ordered in (True, False):
        sizes = range(1, LAST_SIZE + 1)
        hists = {n: child_hist(n, ordered) for n in sizes}
        maxima = {n: max(hist) for n, hist in hists.items()}
        if ordered:
            counts["plane_shapes_through_cutoff"] = sum(sum(hist.values()) for hist in hists.values())
        for n in range(2, LAST_SIZE + 1):
            upper = max(maxima[i] * maxima[n-i] / (i * (n-i)) for i in range(1, n))
            assert harmonic(n-1) * maxima[n] / n <= upper
            counts["maximum_shape_split_bounds"] += 1
        for trial_rate in (Q(1, 4), Q(1, 2), Q(4, 5), Q(1)):
            normalized = {n: maxima[n] / (n * trial_rate**n) for n in sizes}
            for cutoff in range(1, LAST_SIZE):
                bound = max(normalized[n] for n in range(1, cutoff + 1))
                if bound < harmonic(cutoff):
                    assert all(normalized[n] <= bound for n in range(cutoff + 1, LAST_SIZE + 1))
                    counts["prefix_barriers_with_later_sizes"] += 1
                else:
                    counts["prefix_barriers_inapplicable"] += 1
        for s in ORDERS:
            moments = {n: moment(hist, s) for n, hist in hists.items()}
            for t in (1, 2, 4):
                for n, hist in hists.items():
                    left = moment(hist, s + t)
                    right = maxima[n]**t * moments[n]
                    assert left <= right
                    assert (left < right) == (len(hist) > 1)
                    counts["finite_tilt_bounds"] += 1
                    counts["strict_finite_tilt_bounds"] += left < right
            normalizer = 2**(s-1) if ordered else 1
            for trial_rate in (Q(1, 2), Q(4, 5), Q(1)):
                # The homogeneous coefficient identity is exact at any geometric scaling.
                coefficients = {n: moments[n] / (normalizer * n**s * trial_rate**n) for n in sizes}
                for n in range(2, LAST_SIZE + 1):
                    square = sum(coefficients[i] * coefficients[n-i] for i in range(1, n))
                    discount = Q(0)
                    if not ordered and n % 2 == 0:
                        m = n // 2
                        discount = (1-Q(1, 2**(s-1))) * moment(hists[m], 2*s) / (m**(2*s) * trial_rate**n)
                    kernel_moment = harmonic(n-1) ** (-s)
                    assert coefficients[n] == kernel_moment * (square - discount) / 2
                    counts["radial_coefficient_checks"] += 1
                    counts["nonzero_diagonal_checks"] += discount > 0
    return counts


def certified_consequences():
    # Public enclosures in PRs 3942 (collision rate) and 3944 (largest shape).
    maximum_upper, collision_lower = Q(48610, 100000), Q(43175, 100000)
    upper_tilted_rate = maximum_upper**2 / collision_lower
    lower_squared_radius = 1 / upper_tilted_rate
    assert upper_tilted_rate < Q(548, 1000)
    assert lower_squared_radius > Q(135, 100)**2
    return {"upper_rate_largest_squared_weight": str(upper_tilted_rate),
            "lower_bound_diagonal_radius_squared": str(lower_squared_radius)}


if __name__ == "__main__":
    print(json.dumps({"integer_orders": ORDERS, "maximum_leaves": LAST_SIZE,
                      "harmonic_moments": kernel_checks(), "enumerated_tree_laws": tree_checks(),
                      "unordered_two_tree_certificate": certified_consequences()},
                     indent=2, sort_keys=True))
