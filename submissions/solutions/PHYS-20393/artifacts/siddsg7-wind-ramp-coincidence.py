"""Test wind-ramp metrics using exact daily reversals of EIA-930 inputs."""

import argparse
import csv
from datetime import date, datetime, timedelta
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path

AUTHORITIES = ("ERCO", "SWPP", "MISO", "PJM", "NYIS", "ISNE")
WIND = "Net Generation (MW) from Wind"
ADJUSTED_WIND = f"{WIND} (Adjusted)"
STAMP = "UTC Time at End of Hour"
SHA256 = {
    2023: "a0e14e9c07ab4cc1de3e384c7be890b0c61d9de3fe04ad3ae5ec739f1f35ec1b",
    2024: "26768c495c3ba987e29d79df2e40d4e741f9dbcff086f53c12ff774465756a10",
}
DIRECTIONS = list(product((0, 1), repeat=len(AUTHORITIES) - 1))


def ramp(values):
    return tuple(b - a for a, b in zip(values, values[1:]))


def quantile(values, percentile):
    rank = (percentile * len(values) + 99) // 100
    return sorted(values)[rank - 1]


def load_days(path, year, column):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256[year]:
        raise ValueError(f"Unexpected EIA snapshot: {path}")
    by_authority = {name: {} for name in AUTHORITIES}
    start, end = date(year, 1, 1), date(year, 7, 1)
    with path.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream):
            authority = row["Balancing Authority"]
            if authority not in by_authority or not row[column]:
                continue
            timestamp = datetime.strptime(row[STAMP], "%m/%d/%Y %I:%M:%S %p")
            if not start <= timestamp.date() < end:
                continue
            if timestamp.minute or timestamp.second or timestamp in by_authority[authority]:
                raise ValueError(f"Unexpected timestamp for {authority}: {timestamp}")
            by_authority[authority][timestamp] = int(row[column])

    available = set.intersection(*(set(series) for series in by_authority.values()))
    rows = {}
    dropped = []
    for index in range((end - start).days):
        day = start + timedelta(days=index)
        hours = [datetime(day.year, day.month, day.day, hour) for hour in range(24)]
        if not all(timestamp in available for timestamp in hours):
            dropped.append(day.isoformat())
            continue
        rows[day] = [tuple(by_authority[ba][h] for h in hours) for ba in AUTHORITIES]
    return rows, dropped


def worst_within_reversals(regions):
    # Reversing every series just reverses and negates the whole aggregate ramp series.
    # Holding ERCO's orientation fixed therefore preserves the same peak extrema.
    fixed = ramp(regions[0])
    choices = [(ramp(series), ramp(series[::-1])) for series in regions[1:]]
    best_peak, best = -1, None
    minimum_peak = None
    for directions in DIRECTIONS:
        aggregate = tuple(sum(parts) for parts in zip(
            fixed, *(alternatives[choice] for alternatives, choice in zip(choices, directions))
        ))
        peak = max(map(abs, aggregate))
        minimum_peak = peak if minimum_peak is None else min(peak, minimum_peak)
        if peak > best_peak:
            best_peak, best = peak, directions
    candidate = [regions[0]] + [
        series[::-1] if reverse else series for series, reverse in zip(regions[1:], best)
    ]
    for original, alternative in zip(regions, candidate):
        assert sorted(original) == sorted(alternative)
        assert sum(original) == sum(alternative)
        assert sorted(map(abs, ramp(original))) == sorted(map(abs, ramp(alternative)))
    return candidate, minimum_peak


def stats(daily, hourly):
    return {
        "median_daily_peak_MW": quantile(daily, 50),
        "p95_daily_peak_MW": quantile(daily, 95),
        "max_daily_peak_MW": max(daily),
        "p95_all_hourly_absolute_ramps_MW": quantile(hourly, 95),
        "p99_all_hourly_absolute_ramps_MW": quantile(hourly, 99),
    }


def evaluate(path, year, column):
    days, dropped = load_days(path, year, column)
    unmodified, optimized, lower, all_observed, all_alternatives = [], [], [], [], []
    max_change, example = 0, None
    for day, regions in sorted(days.items()):
        candidate, minimum = worst_within_reversals(regions)
        before = [abs(x) for x in ramp(tuple(map(sum, zip(*regions))))]
        after = [abs(x) for x in ramp(tuple(map(sum, zip(*candidate))))]
        original_peak, new_peak = max(before), max(after)
        assert minimum <= original_peak <= new_peak
        unmodified.append(original_peak)
        optimized.append(new_peak)
        lower.append(minimum)
        all_observed.extend(before)
        all_alternatives.extend(after)
        if new_peak - original_peak > max_change:
            max_change = new_peak - original_peak
            example = {
                "UTC_date": day.isoformat(),
                "original_daily_peak_MW": original_peak,
                "increased_daily_peak_MW": new_peak,
                "max_increase_MW": max_change,
            }
    return {
        "complete_UTC_days": len(days),
        "dropped_UTC_days": dropped,
        "observed": stats(unmodified, all_observed),
        "maximizing_reversals": stats(optimized, all_alternatives),
        "minimizing_reversals_p95_daily_peak_MW": quantile(lower, 95),
        "days_with_increased_peak": sum(b > a for a, b in zip(unmodified, optimized)),
        "relative_p95_daily_peak_increase_pct": round(
            float(100 * Fraction(quantile(optimized, 95) - quantile(unmodified, 95), quantile(unmodified, 95))), 4
        ),
        "largest_daily_increase": example,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv_2023", type=Path)
    parser.add_argument("csv_2024", type=Path)
    args = parser.parse_args()
    print(json.dumps({
        "balancing_authorities": AUTHORITIES,
        "scope": "Wind net generation, 23 changes within each complete UTC day",
        "yearly_results": {
            year: {
                "EIA_adjusted": evaluate(path, year, ADJUSTED_WIND),
                "raw_reported_sensitivity": evaluate(path, year, WIND),
            }
            for year, path in ((2023, args.csv_2023), (2024, args.csv_2024))
        },
    }, indent=2))


if __name__ == "__main__":
    main()
