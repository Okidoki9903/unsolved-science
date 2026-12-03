"""Lower bounds on mean absolute discrepancy for a fixed number of matched readings."""

import csv
from fractions import Fraction
from itertools import combinations
import json
from math import ceil, isqrt
from pathlib import Path


DEVICES = ("Navigator", "G4", "Enlite")
PAIRS = tuple(combinations(DEVICES, 2))
HERE = Path(__file__).resolve().parent


def load_figures():
    figures = {}
    with (HERE / "legends.csv").open() as stream:
        for row in csv.DictReader(stream):
            figure = int(row.pop("figure"))
            device = row.pop("device")
            group = figures.setdefault(figure, {})
            assert device not in group
            group[device] = {key: int(value) for key, value in row.items()}
    assert set(figures) == set(range(1, 25))
    for group in figures.values():
        assert set(group) == set(DEVICES)
        assert len({s["reference_count"] for s in group.values()}) == 1
        for s in group.values():
            assert 0 < s["reference_pairs"] <= s["reference_count"]
            assert s["min"] <= s["mean"] <= s["max"] and s["sd"] > 0
    return figures


def upper_sqrt(ratio):
    """Round a nonnegative square root toward +infinity on a rational grid."""
    grid = 10**12
    numerator = ratio.numerator * grid**2
    root = isqrt(numerator // ratio.denominator)
    if root**2 * ratio.denominator < numerator:
        root += 1
    return Fraction(root, grid)


def interval(stream, k, radius, use_sd):
    n = stream["count"]
    assert 1 <= k <= n
    low, high = stream["min"] - radius, stream["max"] + radius
    mean_low, mean_high = stream["mean"] - radius, stream["mean"] + radius
    lower = max(low, (n * mean_low - (n-k) * high) / k)
    upper = min(high, (n * mean_high - (n-k) * low) / k)
    if use_sd:
        spread = (stream["sd"] + radius) * upper_sqrt(Fraction(n-k, k))
        lower = max(lower, mean_low - spread)
        upper = min(upper, mean_high + spread)
    assert lower <= upper
    return lower, upper


def lower_distance(first, second):
    return max(Fraction(0), first[0] - second[1], second[0] - first[1])


def downward(value):
    """Keep eight decimals without rounding a lower bound upwards."""
    units = value * 10**8
    return units.numerator // units.denominator / 10**8


def scenario(figures, percent, radius, use_sd):
    by_pair = {}
    confirmed_sum = Fraction(0)
    records = []
    for pair in PAIRS:
        values = []
        n_paired = 0
        for figure, group in sorted(figures.items()):
            a, b = (group[device] for device in pair)
            k = ceil(Fraction(percent * min(a["count"], b["count"]), 100))
            distance = lower_distance(interval(a, k, radius, use_sd), interval(b, k, radius, use_sd))
            values.append(distance)
            if figure not in (18, 24):
                confirmed_sum += distance
            n_paired += k
            if percent == 100 and radius == Fraction(1, 2) and use_sd:
                records.append(dict(figure=figure, pair="/".join(pair), pairs=k, lower_mg_dl=downward(distance)))
        by_pair["/".join(pair)] = (sum(values) / len(values), n_paired, sum(v > 0 for v in values))
    return {
        "retained_percent_of_shorter": percent,
        "rounding_allowance_mg_dl": float(radius),
        "use_sd": use_sd,
        "cohort_lower_mg_dl": downward(sum(row[0] for row in by_pair.values()) / len(PAIRS)),
        "cohort_lower_zero_for_figures_18_and_24_mg_dl": downward(confirmed_sum / (len(figures) * len(PAIRS))),
        "per_device_pair": {key: dict(lower_mg_dl=downward(v), pairs=n, positive_experiments=positive)
                            for key, (v, n, positive) in by_pair.items()},
    }, records


def reference_coverage(figures):
    out = {}
    for devices in (*PAIRS, DEVICES):
        lower = upper = 0
        for group in figures.values():
            total = group[DEVICES[0]]["reference_count"]
            counts = [group[device]["reference_pairs"] for device in devices]
            lower += max(0, sum(counts) - (len(devices)-1) * total)
            upper += min(counts)
        out["/".join(devices)] = [lower, upper]
    return out


def calculate():
    figures = load_figures()
    scenarios, primary = [], []
    for percent in (100, 95, 90):
        for radius in (Fraction(1, 2), Fraction(1)):
            for use_sd in (True, False):
                result, records = scenario(figures, percent, radius, use_sd)
                scenarios.append(result)
                primary.extend(records)
    return dict(
        study_doi="10.1177/1932296814532203",
        participants=len(figures),
        native_counts={d: sum(g[d]["count"] for g in figures.values()) for d in DEVICES},
        reference_events=sum(g[DEVICES[0]]["reference_count"] for g in figures.values()),
        events_paired_to_each_device={d: sum(g[d]["reference_pairs"] for g in figures.values()) for d in DEVICES},
        common_reference_event_intervals=reference_coverage(figures),
        scenarios=scenarios,
        primary_per_experiment=primary,
    )


if __name__ == "__main__":
    print(json.dumps(calculate(), indent=2))
