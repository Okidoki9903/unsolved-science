"""Check sharp household poverty-exit bounds using exact rational arithmetic."""

import json
from fractions import Fraction
from functools import cache
from itertools import product


def exit_bounds(n, total, transfer, line):
    if transfer == 0:
        return 0, 0
    post_total = total + transfer
    lower = int(total < line and post_total >= n * line)
    possible_all = total < n * line <= post_total
    upper = n if possible_all else min(n - 1, post_total // line)
    return lower, upper


def witness(n, total, transfer, line, exits):
    """Return pre-transfer consumption and increments for a feasible exit count."""
    if exits == 0:
        if transfer and total < line:
            return [total / n] * n, [transfer / n] * n
        return [total] + [0] * (n - 1), [transfer] + [0] * (n - 1)
    if exits == n:
        return [total / n] * n, [transfer / n] * n

    deficit = min(line / 2, transfer / (2 * exits))
    pre_exit = min(total / exits, line - deficit)
    pre = [pre_exit] * exits + [total - exits * pre_exit] + [0] * (n - exits - 1)
    increment = [line - pre_exit] * exits + [0] * (n - exits)
    increment[0] += transfer - sum(increment)
    return pre, increment


def exit_count(pre, increments, line):
    return sum(x < line <= x + gain for x, gain in zip(pre, increments, strict=True))


@cache
def allocations(n, total):
    """Enumerate every way to allocate an integer total to labelled people."""
    if n == 1:
        return ((total,),)
    return tuple(
        (first, *rest)
        for first in range(total + 1)
        for rest in allocations(n - 1, total - first)
    )


def check_integer_allocations():
    cases = checked = proper_subsets = 0
    for n, total, transfer, line in product(range(1, 5), range(9), range(9), range(1, 5)):
        observed = set()
        for pre, increments in product(allocations(n, total), allocations(n, transfer)):
            observed.add(exit_count(pre, increments, line))
            checked += 1
        lower, upper = exit_bounds(n, total, transfer, line)
        rational_counts = set(range(lower, upper + 1))
        assert observed <= rational_counts
        proper_subsets += observed < rational_counts
        cases += 1
    return {"cases": cases, "allocation_pairs": checked, "proper_subsets": proper_subsets}


def check_rational_witnesses():
    cases = checked = 0
    totals = [Fraction(i, 3) for i in range(37)]
    lines = [Fraction(1, 6), Fraction(1, 2), Fraction(1), Fraction(7, 3)]
    for n, total, transfer, line in product(range(1, 11), totals, totals, lines):
        lower, upper = exit_bounds(n, total, transfer, line)
        for count in range(lower, upper + 1):
            pre, increments = witness(n, total, transfer, line, count)
            assert len(pre) == len(increments) == n
            assert sum(pre) == total and sum(increments) == transfer
            assert min(pre) >= 0 and min(increments) >= 0
            assert exit_count(pre, increments, line) == count
            checked += 1
        cases += 1
    return {"cases": cases, "witnesses": checked}


def examples():
    line = 10
    allocations_by_household = {
        "A": {"pre": [8, 8, 8, 8], "increments": [[3, 3, 3, 3], [12, 0, 0, 0]]},
        "B": {"pre": [9, 9, 9, 15], "increments": [[0, 0, 0, 12], [1, 1, 1, 9]]},
    }
    for row in allocations_by_household.values():
        row["total"] = sum(row["pre"])
        row["exits"] = [exit_count(row["pre"], increments, line) for increments in row["increments"]]
        assert all(sum(increments) == 12 for increments in row["increments"])
    assert allocations_by_household["A"]["exits"] == [4, 1]
    assert allocations_by_household["B"]["exits"] == [0, 3]
    return {"line": line, "budget": 12, "households": allocations_by_household}


if __name__ == "__main__":
    print(json.dumps({
        "entry": "SOC-20763",
        "integer_enumeration": check_integer_allocations(),
        "rational_constructions": check_rational_witnesses(),
        "same_budget_ranking_reversal": examples(),
    }, indent=2))
