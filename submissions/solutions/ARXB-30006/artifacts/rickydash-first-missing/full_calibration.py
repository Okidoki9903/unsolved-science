"""Certify global TV and tail errors by exhausting the finite host's possible support."""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from math import comb, lcm

from all_sizes import shape_masses, tail
from finite_check import direct_count_bounds, positive_coupon_law
from finite_probability import HOSTS, atom_bounds, count_enclosures, decimal_band, mixture


def balanced_coupons(masses, maximum):
    """Combine disjoint alphabets in pairs, counting weighted words that use every type."""
    denominator = lcm(*(p.denominator for p in masses))
    groups = []
    for p, copies in masses.items():
        weight = int(denominator*p)
        words = [0]+[weight**m for m in range(1,maximum+1)]
        groups.extend([(1, words)]*copies)
    binomial = [[comb(m,r) for r in range(m+1)] for m in range(maximum+1)]
    while len(groups) > 1:
        next_groups = []
        for idx in range(0, len(groups)-1, 2):
            a, left = groups[idx]
            b, right = groups[idx+1]
            merged = [0]*(maximum+1)
            for m in range(a+b, maximum+1):
                merged[m] = sum(binomial[m][r]*left[r]*right[m-r] for r in range(a,m-b+1))
            next_groups.append((a+b,merged))
        if len(groups) % 2:
            next_groups.append(groups[-1])
        groups = next_groups
    return [Q(x,denominator**m) for m,x in enumerate(groups[0][1])]


def absolute_gap(a, b):
    return max(Q(0),a[0]-b[1],b[0]-a[1]), max(a[1]-b[0],b[1]-a[0])


def calculate(independent):
    conventions = ("ordered","unordered")
    cutoffs = {}
    requested = defaultdict(set)
    hosts_at_size = defaultdict(set)
    for convention in conventions:
        for n in HOSTS:
            j = 3
            while sum(shape_masses(convention,j).values()) <= n//j:
                requested[convention,j].add(n)
                hosts_at_size[j].add(n)
                j += 1
            cutoffs[convention,n] = j

    count_method = direct_count_bounds if independent else count_enclosures
    counts = {j:count_method(j, ns) for j,ns in hosts_at_size.items()}
    finite = {}
    for (convention,j), ns in requested.items():
        maximum = max(ns)//j
        if independent:
            fixed = balanced_coupons(shape_masses(convention,j), maximum)
        else:
            fixed = positive_coupon_law(convention,j,maximum)
        for n in ns:
            finite[convention,n,j] = mixture(counts[j][n],fixed)

    results = {}
    for (convention,n), cutoff in cutoffs.items():
        actual_before = predicted_before = (Q(1),Q(1))
        tv_low = tv_high = Q(0)
        sup_low = sup_high = Q(0)
        atoms = {}
        for j in range(3,cutoff+1):
            actual = finite[convention,n,j] if j < cutoff else (Q(0),Q(0))
            predicted = tail(convention,n,j)
            p = atom_bounds(actual_before,actual)
            q = atom_bounds(predicted_before,predicted)
            # True mass above cutoff is zero. All positive true-minus-forecast
            # differences therefore occur among the atoms visited in this loop.
            tv_low += max(0,p[0]-q[1])
            tv_high += max(0,p[1]-q[0])
            lo,hi = absolute_gap(actual,predicted)
            sup_low, sup_high = max(lo,sup_low), max(hi,sup_high)
            atoms[str(j)] = {"tree":decimal_band(p), "forecast":decimal_band(q)}
            actual_before, predicted_before = actual, predicted
        results[f"{convention}_{n}"] = {
            "largest_possible_size_upper_bound":cutoff, "atoms":atoms,
            "forecast_mass_above_support_bound":decimal_band(predicted_before),
            "maximum_absolute_tail_error":decimal_band((sup_low,sup_high)),
            "full_total_variation":decimal_band((tv_low,min(Q(1),tv_high)))}
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent",action="store_true",
                        help="use direct split weights and balanced word counts")
    print(json.dumps(calculate(parser.parse_args().independent),indent=2))
