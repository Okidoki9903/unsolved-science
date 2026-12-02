"""Construct exact matches of the sample occupancy law with different support sizes."""

import json
from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from math import factorial, gcd, lcm, prod


def matched_groups(training_size, gap):
    nodes = [0, 1] + [j * gap for j in range(1, training_size + 1)]
    denominators = [prod(x - y for y in nodes if x != y) for x in nodes]
    multiplier = lcm(*denominators)
    weights = [multiplier // value for value in denominators]
    common_factor = reduce(gcd, weights)
    weights = [value // common_factor for value in weights]
    for exponent in range(training_size + 1):
        assert sum(weight * node ** exponent for weight, node in zip(weights, nodes, strict=True)) == 0
    first_unmatched_sum = sum(weight * node ** (training_size + 1) for weight, node in zip(weights, nodes, strict=True))
    assert first_unmatched_sum == multiplier // common_factor

    groups = [
        tuple((node, abs(weight)) for node, weight in zip(nodes, weights, strict=True) if node and sign * weight > 0)
        for sign in (1, -1)
    ]
    normalizer = sum(node * count for node, count in groups[0])
    assert sum(node * count for node, count in groups[1]) == normalizer
    return nodes, weights, groups, normalizer, first_unmatched_sum


def integer_partitions(total, minimum=1):
    if total == 0:
        yield ()
        return
    for first in range(minimum, total + 1):
        for rest in integer_partitions(total - first, first):
            yield (first, *rest)


def pattern_numerator(block_sizes, groups):
    """Directly sum masses for assignments of distinct species to blocks."""
    @cache
    def assign(block, used):
        if block == len(block_sizes):
            return 1
        value = 0
        for index, (mass, count) in enumerate(groups):
            available = count - used[index]
            if available:
                after = used[:index] + (used[index] + 1,) + used[index + 1:]
                value += available * mass ** block_sizes[block] * assign(block + 1, after)
        return value

    return assign(0, (0,) * len(groups))


def pattern_count(block_sizes):
    sample_size = sum(block_sizes)
    denominator = prod(factorial(size) for size in block_sizes)
    denominator *= prod(factorial(count) for count in Counter(block_sizes).values())
    assert factorial(sample_size) % denominator == 0
    return factorial(sample_size) // denominator


def exact_forecast(groups, normalizer, training_size, horizon, distinct_history):
    """Expected new distinct species, optionally conditional on all previous draws differing."""
    history_denominator = normalizer ** training_size
    if distinct_history:
        history_denominator = pattern_numerator((1,) * training_size, groups)
    future_denominator = normalizer ** horizon
    numerator = 0
    for index, (mass, count) in enumerate(groups):
        past_absence = (normalizer - mass) ** training_size
        if distinct_history:
            reduced = groups[:index] + ((mass, count - 1),) + groups[index + 1:]
            past_absence = pattern_numerator((1,) * training_size, reduced)
        future_presence = future_denominator - (normalizer - mass) ** horizon
        numerator += count * past_absence * future_presence
    return Fraction(numerator, history_denominator * future_denominator)


def six_decimal_interval(value):
    scale = 10 ** 6
    lower, remainder = divmod(value.numerator * scale, value.denominator)

    def display(scaled):
        whole, decimals = divmod(scaled, scale)
        return f"{whole}.{decimals:06d}"

    return [display(lower), display(lower + bool(remainder))]


def case(training_size, gap, forecast_lengths=()):
    nodes, weights, groups, normalizer, first_unmatched_sum = matched_groups(training_size, gap)
    size = [sum(count for _, count in group) for group in groups]
    assert abs(size[0] - size[1]) == abs(weights[0])
    total = labeled_patterns = 0
    shape_probabilities = {}
    for shape in integer_partitions(training_size):
        exact_numerators = [pattern_numerator(shape, group) for group in groups]
        assert exact_numerators[0] == exact_numerators[1]
        count = pattern_count(shape)
        total += count * exact_numerators[0]
        labeled_patterns += count
        shape_probabilities["+".join(map(str, shape))] = str(Fraction(count * exact_numerators[0], normalizer ** training_size))
    assert total == normalizer ** training_size

    next_new = [exact_forecast(group, normalizer, training_size, 1, False) for group in groups]
    signed_delta = Fraction((-1) ** training_size * first_unmatched_sum, normalizer ** (training_size + 1))
    assert next_new[0] - next_new[1] == signed_delta != 0
    forecasts = []
    for horizon in forecast_lengths:
        for distinct_history in (False, True):
            first, second = [
                exact_forecast(group, normalizer, training_size, horizon, distinct_history) for group in groups
            ]
            forecasts.append({
                "future_draws": horizon,
                "condition_on_all_training_draws_distinct": distinct_history,
                "positive_expected_new_interval": six_decimal_interval(first),
                "negative_expected_new_interval": six_decimal_interval(second),
                "absolute_difference_interval": six_decimal_interval(abs(first - second)),
            })
    return {
        "training_draws": training_size,
        "node_spacing": gap,
        "nodes": nodes,
        "signed_multiplicities": weights,
        "probability_denominator": normalizer,
        "positive_and_negative_support_sizes": size,
        "set_partitions_checked_by_shape": labeled_patterns,
        "occupancy_shape_probabilities": shape_probabilities,
        "first_new_probability_positive_minus_negative_exact": str(signed_delta),
        "forecast_expectations": forecasts,
    }


if __name__ == "__main__":
    print(json.dumps({
        "cases": [
            case(3, 2, (25, 100)),
            case(4, 4, (1, 1000, 10000, 100000)),
            case(4, 100),
            case(6, 4),
            case(8, 4),
        ],
    }, indent=2))
