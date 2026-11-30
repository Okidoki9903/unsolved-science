"""Exact compatible gross-value ranks from discounted one-item purchase slots."""

import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm


@dataclass(frozen=True)
class Observation:
    prices: tuple
    order: tuple


def constraints(observations, rank):
    """Edge j->i with weight k denotes the strict inequality v[i]-v[j]>k."""
    edges = {(later, earlier): Fraction(0) for earlier, later in combinations(rank, 2)}
    for observation in observations:
        for earlier, later in combinations(observation.order, 2):
            edge = later, earlier
            weight = Fraction(observation.prices[earlier]) - Fraction(observation.prices[later])
            edges[edge] = max(edges.get(edge, weight), weight)
    return edges


def find_values(observations, rank):
    n = len(rank)
    edges = constraints(observations, rank)
    denominator = lcm(*(value.denominator for value in edges.values()))
    unit = denominator * (n + 1)
    integer_edges = [(source, target, int(weight * unit) + 1) for (source, target), weight in edges.items()]
    best = [0] * n
    for _ in range(n):
        next_values = best.copy()
        for source, target, gain in integer_edges:
            next_values[target] = max(next_values[target], best[source] + gain)
        if next_values == best:
            values = [Fraction(value, unit) for value in best]
            assert all(values[target] - values[source] > weight for (source, target), weight in edges.items())
            offset = max(1 + observation.prices[i] - value for observation in observations for i, value in enumerate(values))
            return [value + offset for value in values]
        best = next_values
    return None


def first_obstruction(edges, n):
    """Direct verification by enumerating simple cycles, including two-edge cycles."""
    for size in range(2, n + 1):
        for vertices in combinations(range(n), size):
            for tail in permutations(vertices[1:]):
                cycle = (vertices[0], *tail, vertices[0])
                pairs = tuple(zip(cycle, cycle[1:]))
                if all(edge in edges for edge in pairs):
                    weight = sum(edges[edge] for edge in pairs)
                    if weight >= 0:
                        return {"cycle": cycle, "weight_sum": str(weight)}
    return None


def passes_pair_rule(observation, rank):
    positions = {item: i for i, item in enumerate(rank)}
    return all(
        positions[earlier] < positions[later] or observation.prices[earlier] < observation.prices[later]
        for earlier, later in combinations(observation.order, 2)
    )


def verify_optimal_orders(observations, rank, values):
    n = len(rank)
    assert tuple(sorted(range(n), key=values.__getitem__, reverse=True)) == rank
    for observation in observations:
        net = [value - price for value, price in zip(values, observation.prices, strict=True)]
        assert min(net) > 0

        def score(order):
            return sum((n - time) * net[item] for time, item in enumerate(order))

        winner = score(observation.order)
        assert all(winner > score(other) for other in permutations(range(n)) if other != observation.order)


def check_grids():
    results = {}
    for n in (2, 3, 4):
        checks = mismatches = 0
        for prices in product(range(1, 4), repeat=n):
            observation = Observation(prices, tuple(range(n)))
            for rank in permutations(range(n)):
                constraints_graph = constraints((observation,), rank)
                obstruction = first_obstruction(constraints_graph, n)
                values = find_values((observation,), rank)
                assert (values is None) == (obstruction is not None)
                if values is not None:
                    verify_optimal_orders((observation,), rank, values)
                if passes_pair_rule(observation, rank) and values is None:
                    mismatches += 1
                checks += 1
        assert (mismatches > 0) == (n == 4)
        results[n] = {"candidate_ranks_checked": checks, "pairwise_false_acceptances": mismatches}
    return results


def compatible(observations):
    witness = {}
    for rank in permutations(range(len(observations[0].prices))):
        values = find_values(observations, rank)
        if values is not None:
            verify_optimal_orders(observations, rank, values)
            witness[rank] = [str(value) for value in values]
    return witness


def names(indices):
    return "".join(chr(ord("A") + item) for item in indices)


def single_example():
    observation = Observation((1, 2, 3, 2), (0, 1, 2, 3))
    rejected = (1, 2, 3, 0)
    assert passes_pair_rule(observation, rejected)
    feasible = compatible((observation,))
    assert rejected not in feasible
    yes_by_pairs = [rank for rank in permutations(range(4)) if passes_pair_rule(observation, rank)]
    entailed_pairs = [
        names((i, j)) for i, j in permutations(range(4), 2)
        if all(candidate.index(i) < candidate.index(j) for candidate in feasible)
    ]
    assert entailed_pairs == ["BD", "CD"]
    return {
        "prices_A_through_D": observation.prices,
        "observed_order": names(observation.order),
        "compatible_ranks_and_witness_values": {names(rank): values for rank, values in feasible.items()},
        "false_acceptances_under_pair_rule": [names(rank) for rank in yes_by_pairs if rank not in feasible],
        "all_pair_comparisons_shared_by_compatible_ranks": entailed_pairs,
        "obstruction_for_BCDA": first_obstruction(constraints((observation,), rejected), 4),
    }


def joint_example():
    first = Observation((1, 1, 2), (0, 1, 2))
    second = Observation((2, 1, 1), (2, 0, 1))
    separate_intersection = set(compatible((first,))) & set(compatible((second,)))
    joint = compatible((first, second))
    assert separate_intersection == {(0, 2, 1), (2, 0, 1)} and set(joint) == {(0, 2, 1)}
    return {
        "rounds": [{"prices_A_through_C": row.prices, "observed_order": names(row.order)} for row in (first, second)],
        "intersection_ignoring_shared_values": [names(rank) for rank in sorted(separate_intersection)],
        "jointly_compatible_ranks_and_witness_values": {names(rank): values for rank, values in joint.items()},
        "joint_obstruction_for_CAB": first_obstruction(constraints((first, second), (2, 0, 1)), 3),
    }


if __name__ == "__main__":
    print(json.dumps({
        "grids": check_grids(),
        "single_example": single_example(),
        "joint_example": joint_example(),
    }, indent=2))
