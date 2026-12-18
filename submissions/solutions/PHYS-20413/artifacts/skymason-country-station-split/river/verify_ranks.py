"""Reproduce published station correlations offline from integer midranks."""

import argparse
import csv
import gzip
import json
import math
from datetime import date
from itertools import groupby
from pathlib import Path
from statistics import median


def check(test, message):
    if not test:
        raise ValueError(message)


def pearson(a, b):
    n = len(a)
    numerator = n * sum(x * y for x, y in zip(a, b, strict=True)) - sum(a) * sum(b)
    denominator = math.sqrt(
        (n * sum(x * x for x in a) - sum(a) ** 2)
        * (n * sum(y * y for y in b) - sum(b) ** 2)
    )
    return numerator / denominator


def near(a, b):
    return math.isclose(a, b, rel_tol=1e-12, abs_tol=1e-12)


def run(folder):
    scores = {}
    with (folder / "gauge_scores.csv").open(newline="") as file:
        for row in csv.DictReader(file):
            check(row["target"] not in scores, "Duplicate target")
            scores[row["target"]] = row
    recomputed = {}
    with gzip.open(folder / "daily_ranks.csv.gz", "rt", newline="") as stream:
        rows = csv.DictReader(stream)
        for gauge, group in groupby(rows, key=lambda r: r["target"]):
            check(
                gauge not in recomputed and gauge in scores, "Unknown or repeated gauge"
            )
            group = list(group)
            days = [date.fromisoformat(r["date"]) for r in group]
            check(
                len(set(days)) == len(days)
                and min(days) >= date(2001, 1, 1)
                and max(days) <= date(2010, 12, 31),
                "Date coverage mismatch",
            )
            n = len(group)
            check(n == int(scores[gauge]["joint_days"]), "Joint-day count mismatch")
            cols = [
                [int(r["twice_rank_" + key]) for r in group]
                for key in ("observed", "nearest", "distinct")
            ]
            for ranks in cols:
                check(
                    min(ranks) >= 2
                    and max(ranks) <= 2 * n
                    and sum(ranks) == n * (n + 1),
                    "Rank range/sum mismatch",
                )
            a, b = (pearson(cols[0], col) for col in cols[1:])
            for k, v in (
                ("rho_nearest", a),
                ("rho_distinct", b),
                ("difference", a - b),
            ):
                check(near(float(scores[gauge][k]), v), f"{gauge}: {k} disagrees")
            recomputed[gauge] = (n, a, b)
    eligible = {k for k, r in scores.items() if r["status"] == "eligible"}
    check(set(recomputed) == eligible, "Rank data and eligible gauges differ")
    differences = [a - b for _, a, b in recomputed.values()]
    stats = {
        "targets_scored": len(recomputed),
        "targets_selected": len(scores),
        "joint_gauge_days": sum(n for n, _, _ in recomputed.values()),
        "median_nearest_correlation": median(a for _, a, _ in recomputed.values()),
        "median_distinct_correlation": median(b for _, _, b in recomputed.values()),
        "median_paired_difference": median(differences),
        "same_station_higher": sum(d > 0 for d in differences),
        "distinct_station_higher": sum(d < 0 for d in differences),
        "ties": differences.count(0),
    }
    summary = json.loads((folder / "summary.json").read_text())
    for k, v in stats.items():
        check(near(summary[k], v), f"Summary mismatch for {k}")
    print(
        f"Verified {len(recomputed)} stations and {stats['joint_gauge_days']:,} paired gauge-days independently."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument(
        "results",
        type=Path,
        nargs="?",
        default=Path(__file__).resolve().parent / "results",
    )
    run(p.parse_args().results)
