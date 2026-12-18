"""Independent finite growth and deletion checks for the bud-extension gap."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial
import json


@cache
def harmonic(n):
    return sum((Fraction(1, j) for j in range(1, n + 1)), Fraction())


@cache
def tree_law(n):
    if n == 1:
        return {(): Fraction(1)}
    law = {}
    for i in range(1, n):
        q = n / (2 * harmonic(n - 1) * i * (n - i))
        for left, a in tree_law(i).items():
            for right, b in tree_law(n - i).items():
                law[left, right] = q * a * b
    assert sum(law.values()) == 1
    return law


@cache
def leaves(tree):
    return 1 if not tree else sum(leaves(child) for child in tree)


@cache
def paths(tree):
    if not tree:
        return ((),)
    return tuple((leaves(tree),) + suffix for child in tree for suffix in paths(child))


def growth_on_trees(t):
    forward, reverse = Counter(), Counter()
    for tree, probability in tree_law(t).items():
        for path in paths(tree):
            if path[-1] != 2:
                outcome = 'insertion'
            elif path[-2] == 3:
                outcome = 'branch'
            else:
                outcome = 'side'
            reverse[outcome] += probability / t
    for tree, probability in tree_law(t - 1).items():
        for path in paths(tree):
            survival = Fraction(1)
            for size in path:
                # Holding time Exp(H_{size-1}), independent stop clock Exp(1/size).
                survival *= harmonic(size - 1) / harmonic(size)
            weight = probability / (t - 1)
            outcome = 'branch' if path[-1] == 2 else 'side'
            forward[outcome] += weight * survival
            forward['insertion'] += weight * (1 - survival)
    assert sum(forward.values()) == sum(reverse.values()) == 1
    assert forward == reverse
    return reverse


def visits(k, limit):
    result = [Fraction(0)] * k + [Fraction(1)]
    for t in range(k + 1, limit + 1):
        result.append(sum(result[j] / (t - j) for j in range(k, t)) / harmonic(t - 1))
    return result


def rank_check(horizon):
    marks = Counter()
    for ranks in permutations(range(horizon + 1)):
        def first_record(seq):
            return next((i for i in range(1, len(seq)) if seq[i] < seq[0]), len(seq))
        swap = (ranks[1], ranks[0]) + ranks[2:]
        assert (swap[1], swap[0]) + swap[2:] == ranks
        d = first_record(ranks)
        marks[d] += 1
        assert (d == 1) != (first_record(swap) == 1)
    total = factorial(horizon + 1)
    for d in range(1, horizon + 1):
        assert Fraction(marks[d], total) == Fraction(1, d * (d + 1))
    assert Fraction(marks[horizon + 1], total) == Fraction(1, horizon + 1)
    return total


def main():
    limit = 64
    two, three = visits(2, limit), visits(3, limit)
    gap = [Fraction(4, 3) * three[t] - two[t] for t in range(3, limit + 1)]
    assert gap[:2] == [Fraction(2, 3), Fraction(1, 11)]
    signs = 0
    differences = gap[1:]
    for _ in range(13):
        assert all(x > 0 for x in differences)
        signs += len(differences)
        differences = [a - b for a, b in zip(differences, differences[1:])]
    examples, deletions, insertions = {}, 0, 0
    for t in range(3, 11):
        observed = growth_on_trees(t)
        branch = Fraction(2, 3) * three[t]
        assert observed['branch'] == branch
        assert observed['side'] == two[t] - branch
        assert observed['insertion'] == 1 - two[t]
        if t <= 6:
            examples[str(t)] = {k: str(observed[k]) for k in ('branch', 'side', 'insertion')}
        deletions += len(tree_law(t)) * t
        insertions += len(tree_law(t - 1)) * (t - 1)
    return {'final_leaf_counts_enumerated': [3, 10], 'marked_final_trees': deletions,
            'old_tree_and_target_bud_cases': insertions, 'sample_event_probabilities': examples,
            'signed_finite_differences_through_order_12': signs, 'highest_final_size': limit,
            'rank_permutations_checked': rank_check(6)}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so the assertions execute.')
    print(json.dumps(main(), indent=2))
