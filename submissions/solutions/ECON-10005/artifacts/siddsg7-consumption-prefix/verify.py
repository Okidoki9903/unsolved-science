#!/usr/bin/env python3
"""Evaluate exact finite-sample equity and bill Euler-moment restrictions."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate, groupby
import json
import math
from pathlib import Path

import pandas as pd


EXPECTED_SHA256 = "b0ebb74a8d1b5b1bc9033fc46a6dcc578736afff8ce1e1086b7840f2649e79b3"
COLUMNS = ["iso", "year", "cpi", "rconsbarro", "eq_tr", "bill_rate"]
WINDOWS = {
    "1900-1938": (1900, 1938),
    "1950-2019": (1950, 2019),
    "1950-2020": (1950, 2020),
    "all-available": (1870, 2020),
    "US-1889-1978": (1889, 1978),
}


def data(path, deflate=True):
    raw = pd.read_stata(path, columns=COLUMNS, convert_categoricals=False)
    assert not raw.duplicated(["iso", "year"]).any()
    samples = {}
    for iso, country in raw.groupby("iso"):
        years = {row.year: row for row in country.itertuples(index=False)}
        sample = []
        for year, row in sorted(years.items()):
            prior = years.get(year - 1)
            if prior is None:
                continue
            inputs = (
                row.cpi, prior.cpi, row.rconsbarro, prior.rconsbarro,
                row.eq_tr, row.bill_rate,
            )
            if not all(math.isfinite(value) for value in inputs):
                continue
            price, last_price, consumption, last_consumption, equity, bill = (
                Fraction(float(value)) for value in inputs
            )
            assert min(price, last_price, consumption, last_consumption) > 0
            assert 1 + equity > 0 and 1 + bill > 0
            scale = last_price / price if deflate else Fraction(1)
            sample.append((year, consumption / last_consumption,
                           (equity - bill) * scale, (1 + bill) * scale))
        samples[iso] = sample
    return samples


def prefixes(sample):
    by_growth = sorted(sample, key=lambda row: row[1])
    groups = []
    for growth, tied in groupby(by_growth, key=lambda row: row[1]):
        group = list(tied)
        groups.append((growth, sum(row[2] for row in group),
                       sum(row[3] for row in group), len(group)))
    excess = list(accumulate(group[1] for group in groups))
    bills = list(accumulate(group[2] for group in groups))
    ratios = [d / b for d, b in zip(excess, bills)]
    return groups, excess, ratios


def positive_ratio_limit(excess):
    total = excess[-1]
    if total == 0:
        return Fraction(1)
    sign = 1 if total > 0 else -1
    counterweight = min(sign * prefix for prefix in excess)
    if counterweight >= 0:
        return None
    return 1 + abs(total) / -counterweight


def check_witness(groups, excess, limit):
    if limit is None:
        assert (excess[-1] > 0 and min(excess) >= 0
                or excess[-1] < 0 and max(excess) <= 0)
        return
    sign = 1 if excess[-1] >= 0 else -1
    cutoff = min(range(len(excess)), key=lambda i: sign * excess[i])
    weights = [limit if i <= cutoff else Fraction(1) for i in range(len(groups))]
    bill_sum = sum(weight * group[2] for weight, group in zip(weights, groups))
    bill_normalized = [weight / bill_sum for weight in weights]
    assert sum(weight * group[2] for weight, group in zip(bill_normalized, groups)) == 1
    assert sum(weight * group[1] for weight, group in zip(bill_normalized, groups)) == 0
    if limit > 1:
        low = 1 + (limit - 1) / 2
        assert sign * excess[-1] + (low - 1) * min(sign * x for x in excess) > 0


def approximate(value):
    return None if value is None else round(float(value), 10)


def crra_unit_interval_signs(groups, limit=10):
    # Rescale CRRA weights by the weight on minimum growth. On each [k,k+1],
    # each nonnegative scaled weight falls from a**k to a**(k+1).
    scale = 10**12
    bounds = [[0, 0] for _ in range(limit)]
    for growth, payoff, _, _ in groups:
        a = groups[0][0] / growth
        powers = [payoff]
        for _ in range(limit):
            powers.append(powers[-1] * a)
        for k, bound in enumerate(bounds):
            low, high = sorted((powers[k] * scale, powers[k + 1] * scale))
            bound[0] += math.floor(low)
            bound[1] += math.ceil(high)
    return ["positive" if low > 0 else "negative" if high < 0 else "undecided"
            for low, high in bounds]


def crra_prefix_bounds_at_integer(groups, gamma):
    scale = 10**12
    terms = [payoff * (groups[0][0] / growth)**gamma * scale
             for growth, payoff, _, _ in groups]
    return (
        list(accumulate(math.floor(term) for term in terms)),
        list(accumulate(math.ceil(term) for term in terms)),
    )


def us_continuous_check(sample, window):
    groups, _, _ = prefixes(sample)
    brackets = {
        "US-1889-1978": (25, 50),
        "1950-2019": (100, 200),
        "all-available": (25, 50),
    }
    if window in brackets:
        lo, hi = brackets[window]
        low_at_lo, _ = crra_prefix_bounds_at_integer(groups, lo)
        _, high_at_hi = crra_prefix_bounds_at_integer(groups, hi)
        assert low_at_lo[-1] > 0 and high_at_hi[-1] < 0
        return {"opposite_sign_bracket": [lo, hi]}
    if window == "1950-2020":
        split = 50
        head = crra_unit_interval_signs(groups, split)
        low_at_split, _ = crra_prefix_bounds_at_integer(groups, split)
        assert set(head) == {"positive"} and min(low_at_split) > 0
        return {
            "positive_at_every_nonnegative_gamma": True,
            "positive_unit_intervals_to_gamma": split,
            "min_tilted_prefix_at_split_lower_bound": min(low_at_split) / 10**12,
        }
    return {}


def pricing(sample, run_deletions=True):
    groups, excess, ratios = prefixes(sample)
    limit = positive_ratio_limit(excess)
    check_witness(groups, excess, limit)
    minimum, maximum = min(ratios), max(ratios)
    mean_excess = excess[-1] / len(sample)
    growth_range = groups[-1][0] / groups[0][0]
    gamma_floor = None
    if limit is not None:
        gamma_floor = 0 if limit == 1 else math.log(float(limit)) / math.log(float(growth_range))
    unit_residuals = {}
    for gamma in (0, 2, 5, 10):
        weights = [float(groups[0][0] / row[1]) ** gamma for row in sample]
        numerator = math.fsum(weight * float(row[2]) for weight, row in zip(weights, sample))
        denominator = math.fsum(weight * float(row[3]) for weight, row in zip(weights, sample))
        unit_residuals[str(gamma)] = approximate(numerator / denominator)
    result = {
        "n": len(sample), "first_year": min(row[0] for row in sample),
        "last_year": max(row[0] for row in sample), "distinct_growth": len(groups),
        "mean_excess": approximate(mean_excess), "bill_scaled_lower": approximate(minimum),
        "bill_scaled_upper": approximate(maximum),
        "nonnegative_feasible": minimum <= 0 <= maximum,
        "positive_feasible": limit is not None,
        "min_weight_ratio": approximate(limit), "necessary_crra_gamma": approximate(gamma_floor),
        "bill_scaled_crra_residual": unit_residuals,
        "ratio_bound_excludes_crra_0_to_10": limit is None or growth_range**10 < limit,
        "crra_unit_interval_signs_0_to_10": crra_unit_interval_signs(groups),
    }
    if run_deletions and len(sample) >= 2:
        flips = []
        for omitted in sample:
            without = [row for row in sample if row[0] != omitted[0]]
            _, remaining, _ = prefixes(without)
            if (positive_ratio_limit(remaining) is None) != (limit is None):
                flips.append(omitted[0])
        result["leave_one_year_feasibility_flips"] = flips
    return result


def synthetic_controls():
    # (growth groups, total, sign patterns) including tied and zero prefixes.
    cases = [
        ([2, -1, 3], None),
        ([-2, 5, 1], Fraction(3)),
        ([0, 1, 2], None),
        ([2, -4, -1], Fraction(5, 2)),
        ([2, -2], Fraction(1)),
        ([0, 0], Fraction(1)),
        ([-1, 1], Fraction(1)),
    ]
    for payoffs, expected in cases:
        sample = [(i, Fraction(i + 1), Fraction(d), Fraction(1 + i, 2))
                  for i, d in enumerate(payoffs)]
        groups, excess, ratios = prefixes(sample)
        assert positive_ratio_limit(excess) == expected
        check_witness(groups, excess, expected)
        assert min(ratios) <= ratios[-1] <= max(ratios)
    tied = [(0, Fraction(1), Fraction(-1), Fraction(1)),
            (1, Fraction(1), Fraction(2), Fraction(1))]
    groups, excess, _ = prefixes(tied)
    assert len(groups) == 1 and positive_ratio_limit(excess) is None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dta", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    digest = sha256(args.dta.read_bytes()).hexdigest()
    assert digest == EXPECTED_SHA256, f"unexpected Stata input SHA-256 {digest}"
    synthetic_controls()
    report = {"input_sha256": digest, "windows": {}}
    real, nominal = data(args.dta), data(args.dta, deflate=False)
    for label, (start, end) in WINDOWS.items():
        country_results = {}
        for iso, observations in real.items():
            if label.startswith("US-") and iso != "USA":
                continue
            sample = [row for row in observations if start <= row[0] <= end]
            if len(sample) < 10:
                continue
            result = pricing(sample)
            nominal_sample = [row for row in nominal[iso] if start <= row[0] <= end]
            nominal_summary = pricing(nominal_sample, run_deletions=False)
            result["nominal_moment_positive_feasible"] = nominal_summary["positive_feasible"]
            if iso == "USA":
                result.update(us_continuous_check(sample, label))
            country_results[iso] = result
        report["windows"][label] = country_results
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
