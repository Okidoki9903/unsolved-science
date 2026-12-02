"""Compute two Poisson maximum laws and verify their ingredients on finite trees."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
import json
from math import comb

from check import clades, ordered_collision, root_split, size, tree_law
from check_windows import expected_counts, unordered_moment


@cache
def count_moments(n, j):
    """First moment and expected number of unordered pairs of size-j clades."""
    if n <= j:
        return Fraction(n == j), Fraction(0)
    mean = pairs = Fraction(0)
    for i in range(1, n):
        ml, fl = count_moments(i, j)
        mr, fr = count_moments(n-i, j)
        probability = root_split(n, i)
        mean += probability * (ml + mr)
        pairs += probability * (fl + fr + ml*mr)
    return mean, pairs


def intensities(n, unordered):
    means = expected_counts(n, 1)
    squared, exact = {}, {}
    for j in range(1, n+1):
        mean, pairs = count_moments(n, j)
        assert mean == means[j]
        collision = unordered_moment(j, 2) if unordered else ordered_collision(j)
        squared[j] = mean**2 * collision / 2
        exact[j] = pairs * collision
    return {"squared_mean": squared, "exact_pair_mean": exact}


def exp_minus(x):
    return (-Decimal(x.numerator)/Decimal(x.denominator)).exp()


def proxy_mass(rates):
    """Poisson maximum PMF, with maximum zero when every count vanishes."""
    out = {}
    tail = Fraction(0)
    for j in reversed(rates):
        out[j] = exp_minus(tail) * (1-exp_minus(rates[j]))
        tail += rates[j]
    out[0] = exp_minus(tail)
    return out


def prediction(n, unordered):
    with localcontext() as ctx:
        ctx.prec = 65
        result = {}
        for kind, values in intensities(n, unordered).items():
            tail = Fraction(0)
            cutoff_law = []
            for j in reversed(values):
                tail += values[j]
                cutoff_law.append({"threshold": j, "tail_intensity": str(tail),
                                   "probability_below": format(exp_minus(tail), ".12g")})
            result[kind] = list(reversed(cutoff_law))
        return {"leaves": n, "shape_convention": "unordered" if unordered else "ordered",
                "maximum_cdf": result}


@cache
def repeated_from_children(t):
    """Shape sets intersect at the lowest common ancestor of each matching pair."""
    if not t:
        return frozenset((t,)), 0
    left, ml = repeated_from_children(t[0])
    right, mr = repeated_from_children(t[1])
    cross = max((size(s) for s in left.intersection(right)), default=0)
    return left.union(right, (t,)), max(ml, mr, cross)


def distance(p, q):
    return sum(abs(p.get(key, 0)-q.get(key, 0)) for key in p.keys() | q.keys()) / 2


def image_law(p, function):
    mass = Counter()
    for key, weight in p.items():
        mass[function(key)] += weight
    return mass


def exact_bernoulli_masks(rates):
    # Rational independent marks give an exact check of the finite coupling
    # inequalities for arbitrary laws. These marks are used only in that check.
    result = {0: Fraction(1)}
    for j, intensity in rates.items():
        if intensity:
            probability = intensity / (1+intensity)
            result = {mask | bit: weight*factor for mask, weight in result.items()
                      for bit, factor in ((0, 1-probability), (1 << (j-1), probability))}
    return result


def coupling_bounds(actual, other, n):
    d = distance(image_law(actual, int.bit_length), image_law(other, int.bit_length))
    tests = informative = 0
    for k in range(1, n+1):
        p = image_law(actual, lambda mask: mask >> (k-1))
        q = image_law(other, lambda mask: mask >> (k-1))
        bound = distance(p, q) + min(p[0], q[0])
        assert d <= bound
        tests += 1
        informative += bound < 1
        above_p = image_law(p, lambda mask: mask >> 1)
        above_q = image_law(q, lambda mask: mask >> 1)
        no_p = sum(weight for mask, weight in p.items() if not mask & 1)
        no_q = sum(weight for mask, weight in q.items() if not mask & 1)
        bound = distance(above_p, above_q) + no_p + no_q
        assert d <= bound
        tests += 1
        informative += bound < 1
    return tests, informative


def exact_checks():
    cases = trees = pair_checks = coupled = informative = probabilities = 0
    examples = {}
    with localcontext() as ctx:
        ctx.prec = 65
        for unordered, last in ((False, 11), (True, 13)):
            for n in range(1, last+1):
                rates = intensities(n, unordered)
                masses, pairs = Counter(), Counter()
                for tree, weight in tree_law(n, unordered).items():
                    counts = Counter(clades(tree))
                    mask = 0
                    for t, count in counts.items():
                        if count >= 2:
                            j = size(t)
                            mask |= 1 << (j-1)
                            pairs[j] += weight*comb(count,2)
                    seen, via_children = repeated_from_children(tree)
                    assert len(seen) == len(counts) and via_children == mask.bit_length()
                    masses[mask] += weight
                    trees += 1
                assert sum(masses.values()) == 1
                for j in range(1, n+1):
                    assert rates["exact_pair_mean"][j] == pairs[j]
                    pair_checks += 1
                actual = image_law(masses, int.bit_length)
                other = exact_bernoulli_masks(rates["exact_pair_mean"])
                checks, nontrivial = coupling_bounds(masses, other, n)
                coupled += checks
                informative += nontrivial
                errors = {}
                for kind, values in rates.items():
                    pmf = proxy_mass(values)
                    assert abs(sum(pmf.values())-1) < Decimal("1e-60")
                    for j in range(1, n+1):
                        tail = sum(v for index, v in values.items() if index >= j)
                        assert abs(sum(p for index, p in pmf.items() if index < j)-exp_minus(tail)) < Decimal("1e-60")
                        probabilities += 1
                    observed = {i: Decimal(v.numerator)/Decimal(v.denominator) for i, v in actual.items()}
                    errors[kind] = format(distance(observed, pmf), ".10f")
                if n == 10:
                    examples["unordered" if unordered else "ordered"] = {
                        "actual_maximum_probabilities": {str(j):str(actual[j]) for j in sorted(actual)},
                        "total_variation_at_10_leaves": errors}
                cases += 1
    return {"tree_size_and_order_cases": cases, "enumerated_shapes_over_all_cases": trees,
            "exact_pair_intensity_comparisons": pair_checks, "maximum_cdf_consistency_checks": probabilities,
            "exact_finite_coupling_bounds": coupled, "coupling_bounds_below_one": informative,
            "examples":examples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--leaves", type=int, help="compute exact rational intensities at this finite size")
    parser.add_argument("--ordering", choices=("ordered", "unordered"), default="unordered")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O so that assertions execute.")
    if args.leaves is not None and args.leaves < 1:
        parser.error("--leaves must be positive")
    output = exact_checks() if args.leaves is None else prediction(args.leaves, args.ordering == "unordered")
    print(json.dumps(output, indent=2, sort_keys=True))
