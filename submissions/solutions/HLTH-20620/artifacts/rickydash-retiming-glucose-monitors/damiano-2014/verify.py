"""Replay the bounds using centered contrasts and exhaustive small finite comparisons."""

import argparse
import csv
from decimal import Decimal as D, ROUND_CEILING, getcontext
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path

from extract_legends import convert


getcontext().prec = 60
HERE = Path(__file__).resolve().parent
DEVICES = ("Navigator", "G4", "Enlite")
PAIR_NAMES = tuple(combinations(DEVICES, 2))


def centered_limits(s, k, radius, sd):
    """The retained mean equals the full mean plus (removed/retained) times a contrast."""
    n, m = s["count"], D(s["mean"])
    q = D(n - k) / k
    a, b = D(s["min"]) - radius, D(s["max"]) + radius
    lo, hi = m-radius, m+radius
    drop_down = min(lo-a, q*(b-lo))
    rise_up = min(b-hi, q*(hi-a))
    if sd:
        variance_limit = D(s["sd"] + radius) * q.sqrt()
        drop_down = min(drop_down, variance_limit)
        rise_up = min(rise_up, variance_limit)
    return lo-drop_down, hi+rise_up


def bound(a, b, k, epsilon, sd):
    lo1, hi1 = centered_limits(a, k, epsilon, sd)
    lo2, hi2 = centered_limits(b, k, epsilon, sd)
    return max(D(0), lo1-hi2, lo2-hi1)


def stored(value, printed):
    # Primary computation uses a rational square-root upper bound, then truncates
    # each reported lower bound to eight decimal places.
    delta = value - D(str(printed))
    assert -D("1e-48") <= delta < D("1.03e-8"), (value, printed)


def verify_report(rows, report):
    records = {}
    for row in rows:
        figure, device, *values = row
        records.setdefault(figure, {})[device] = dict(zip(
            ("count", "mean", "sd", "min", "max", "reference_pairs", "reference_count"), values, strict=True))
    assert sorted(records) == list(range(1, 25))
    assert report["participants"] == 24
    assert report["native_counts"] == {dev: sum(r[dev]["count"] for r in records.values()) for dev in DEVICES}
    refs = [sum(x[dev]["reference_pairs"] for x in records.values()) for dev in DEVICES]
    assert refs == [4645, 4634, 4521]
    assert report["events_paired_to_each_device"] == dict(zip(DEVICES, refs))
    assert report["reference_events"] == sum(x["G4"]["reference_count"] for x in records.values()) == 4657
    # The union of missing labels is largest when disjoint and smallest when nested.
    for group in (*PAIR_NAMES, DEVICES):
        minimum, maximum = 0, 0
        for x in records.values():
            n = x["G4"]["reference_count"]
            missing = [n-x[dev]["reference_pairs"] for dev in group]
            minimum += n-min(n, sum(missing))
            maximum += n-max(missing)
        assert report["common_reference_event_intervals"]["/".join(group)] == [minimum, maximum]

    check_rows = {(x["figure"], x["pair"]): x for x in report["primary_per_experiment"]}
    scenarios = report["scenarios"]
    configs = {(x["retained_percent_of_shorter"], x["rounding_allowance_mg_dl"], x["use_sd"]) for x in scenarios}
    assert configs == set(product((100, 95, 90), (0.5, 1.0), (True, False)))
    assert len(scenarios) == 12 and len(check_rows) == 72
    for case in scenarios:
        eps, percent = D(str(case["rounding_allowance_mg_dl"])), case["retained_percent_of_shorter"]
        all_values, confirmed_values = [], []
        for first, second in PAIR_NAMES:
            key = f"{first}/{second}"
            values, pairs = [], 0
            for figure, group in records.items():
                x, y = group[first], group[second]
                k = (min(x["count"], y["count"]) * percent + 99) // 100
                val = bound(x, y, k, eps, case["use_sd"])
                values.append(val)
                if figure not in (18, 24):
                    confirmed_values.append(val)
                pairs += k
                if eps == D("0.5") and percent == 100 and case["use_sd"]:
                    checked = check_rows[figure, key]
                    assert checked["pairs"] == k
                    stored(val, checked["lower_mg_dl"])
            summary = case["per_device_pair"][key]
            stored(sum(values) / len(values), summary["lower_mg_dl"])
            assert sum(v > 0 for v in values) == summary["positive_experiments"]
            assert pairs == summary["pairs"]
            all_values.extend(values)
        stored(sum(all_values) / 72, case["cohort_lower_mg_dl"])
        stored(sum(confirmed_values) / 72, case["cohort_lower_zero_for_figures_18_and_24_mg_dl"])
    return len(check_rows), len(configs)


def finite_tests():
    streams = []
    n_means = 0
    for n in range(1, 6):
        for xs in combinations_with_replacement((0, 1, 3), n):
            mu = D(sum(xs)) / n
            v = sum((D(x)-mu)**2 for x in xs) / n
            fields = dict(count=n, mean=round(mu), sd=round(v.sqrt()), min=min(xs), max=max(xs))
            subsets = {}
            for k in range(1, n+1):
                subsets[k] = list(combinations(xs, k))
                lower, upper = centered_limits(fields, k, D("0.5"), True)
                for sample in subsets[k]:
                    m = D(sum(sample))/k
                    assert lower-D("1e-48") <= m <= upper+D("1e-48")
                    n_means += 1
            streams.append((fields, subsets))
    n_assignments = 0
    for (a, ax), (b, bx) in combinations_with_replacement(streams, 2):
        for k in range(1, min(a["count"], b["count"])+1):
            # On the real line, sorting minimizes absolute matching cost for fixed subsets.
            exact = min(sum(abs(x-y) for x, y in zip(ix, iy)) for ix in ax[k] for iy in bx[k])
            assert bound(a, b, k, D("0.5"), True)*k <= D(exact)+D("1e-45")
            n_assignments += 1

    checked = 0
    for n in range(1, 6):
        mask = range(1 << n)
        extrema = {}
        for a, b, c in product(mask, repeat=3):
            key = (a.bit_count(), b.bit_count(), c.bit_count())
            triple = (a & b & c).bit_count()
            low, high = extrema.get(key, (n, 0))
            extrema[key] = min(low, triple), max(high, triple)
        for counts, interval in extrema.items():
            assert (max(0, sum(counts)-2*n), min(counts)) == interval
            checked += 1
    return dict(small_finite_streams=len(streams), subset_means_checked=n_means,
                exact_trimmed_assignment_minima_checked=n_assignments, triple_coverage_extrema_checked=checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("article_pdf", type=Path, help="Boston University's article file, linked in README")
    args = parser.parse_args()
    with (HERE / "legends.csv").open() as f:
        source = list(csv.reader(f))[1:]
    source = [[int(row[0]), row[1], *map(int, row[2:])] for row in source]
    assert [row for row in source if row[0] == 8] == convert(args.article_pdf, main_article=True)
    result = json.loads((HERE / "results.json").read_text())
    primary, configs = verify_report(source, result)
    print(json.dumps(dict(primary_experiment_pair_bounds_verified=primary, scenarios_verified=configs,
                          main_article_example_matches_supplement_figure=8, source_aggregate_totals_check=True,
                          **finite_tests()), indent=2))
