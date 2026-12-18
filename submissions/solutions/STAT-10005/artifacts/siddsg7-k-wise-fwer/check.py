"""Verify sharp common-cutoff FWER bounds for k-wise independent uniform p-values."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
import json
from math import comb, prod


def alternating(moment_list):
    return sum((-1)**j * value for j, value in enumerate(moment_list))


def interval(n, k, t):
    terms = [comb(n, j) * t**j for j in range(1, k + 1)]
    truncation = alternating(terms)
    modified = alternating(terms[:-1]) + (-1)**(k-1) * Fraction(k, n) * terms[-1]
    return (modified, truncation) if k % 2 else (truncation, modified)


def invert(moments):
    return {
        j: alternating([comb(l, j) * moments[l] for l in range(j, len(moments))])
        for j in range(len(moments))
    }


def attaining_laws(n, k, t):
    short = invert([comb(n, j) * t**j for j in range(k + 1)])
    tail = invert([comb(n, j) * (t**j - t**k) for j in range(k)])
    tail[n] = t**k
    expected = [comb(n, j) * t**j for j in range(k + 1)]
    for law in (short, tail):
        assert all(p >= 0 for p in law.values())
        assert all(sum(comb(s, j) * p for s, p in law.items()) == m
                   for j, m in enumerate(expected))
    bounds = interval(n, k, t)
    assert tuple(sorted((1 - short[0], 1 - tail[0]))) == bounds
    return short, tail


def independent_enumeration(n, k, t):
    """Check every potential vertex via its Lagrange polynomial and binomial law."""
    lowest, highest = Fraction(1), Fraction(0)
    tested = feasible = 0
    binomial = [comb(n, s) * t**s * (1 - t)**(n-s) for s in range(n+1)]
    for support in combinations(range(n + 1), k + 1):
        tested += 1
        weights = {}
        for x in support:
            other = [y for y in support if y != x]
            numerator = sum(p * prod(z-y for y in other) for z, p in enumerate(binomial))
            weights[x] = numerator / prod(x-y for y in other)
        if min(weights.values()) < 0:
            continue
        feasible += 1
        objective = 1 - weights.get(0, 0)
        lowest, highest = min(lowest, objective), max(highest, objective)
    assert (lowest, highest) == interval(n, k, t)
    return tested, feasible


def fixed(q, digits=12):
    with localcontext() as ctx:
        ctx.prec = 55
        value = Decimal(q.numerator) / Decimal(q.denominator)
        return format(value, f".{digits}f")


def cutoff(n, k, alpha):
    lo, hi = Fraction(0), Fraction(1, n)
    for _ in range(55):
        mid = (lo + hi) / 2
        if interval(n, k, mid)[1] <= alpha:
            lo = mid
        else:
            hi = mid
    assert interval(n, k, lo)[1] <= alpha < interval(n, k, hi)[1]
    return lo, hi


def main():
    cases = supports = feasible = 0
    for n in range(2, 10):
        for k in range(1, n + 1):
            for t in (Fraction(1, 4*n), Fraction(1, 2*n), Fraction(1, n)):
                attaining_laws(n, k, t)
                a, b = independent_enumeration(n, k, t)
                cases += 1
                supports += a
                feasible += b

    examples = []
    n, t, alpha = 20, Fraction(1, 20), Fraction(1, 20)
    with localcontext() as ctx:
        ctx.prec = 60
        sidak = 1 - ((Decimal(19) / 20).ln() / n).exp()
        # Use a rational value strictly below the exact independence cutoff,
        # so a positive excess also certifies the exact cutoff is too liberal.
        lower_sidak = Fraction("0.00256137877653026")
        assert Decimal(lower_sidak.numerator) / lower_sidak.denominator < sidak
        assert (1 - lower_sidak)**n > 1 - alpha
        for k in (1, 2, 3, 4, 5, n):
            attaining_laws(n, k, t)
            lo, hi = interval(n, k, t)
            safe, unsafe = cutoff(n, k, alpha)
            bound_at_lower_sidak = interval(n, k, lower_sidak)[1]
            if k < n:
                assert bound_at_lower_sidak > alpha
            examples.append({
                "k": k,
                "all_null_fwer_interval_at_t_0_05": [str(lo), str(hi)],
                "largest_alpha_0_05_cutoff_rounded": fixed((safe + unsafe) / 2),
                "worst_fwer_at_independence_cutoff_rounded": fixed(
                    interval(n, k, Fraction(sidak))[1], digits=16
                ),
            })

    print(json.dumps({
        "independent_small_case_checks": cases,
        "potential_supports_enumerated": supports,
        "feasible_supports": feasible,
        "twenty_tests_independent_fwer_at_t_0_05": fixed(1 - (1 - t)**n),
        "twenty_tests_independence_cutoff_alpha_0_05": format(sidak, ".16f"),
        "examples": examples,
    }, indent=2))


if __name__ == "__main__":
    main()
