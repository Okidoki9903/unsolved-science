"""Score two fixed nearest-donor forecasts on identical target-day observations."""

import argparse
import csv
import gzip
import io
import json
import math
from datetime import date, timedelta
from functools import lru_cache
from pathlib import Path
from statistics import correlation, median

HERE = Path(__file__).resolve().parent
DAY = timedelta(days=1)


def doubled_ranks(values):
    """Return twice each average rank using integer arithmetic, including ties."""
    order = sorted(range(len(values)), key=values.__getitem__)
    ranks = [0] * len(order)
    left = 0
    while left < len(order):
        right = left + 1
        while right < len(order) and values[order[left]] == values[order[right]]:
            right += 1
        for i in order[left:right]:
            ranks[i] = left + right + 1
        left = right
    return ranks


@lru_cache(maxsize=None)
def read_series(data, collection, station):
    path = data / f"{collection}_{station}.csv.gz"
    observations = {}
    with gzip.open(path, "rt", newline="") as stream:
        for row in csv.DictReader(stream):
            day = date.fromisoformat(row["date"])
            if day in observations:
                raise ValueError(f"Duplicate calendar date in {path.name}: {day}")
            raw = row["flow"].strip()
            value = float(raw) if raw else math.nan
            observations[day] = value if math.isfinite(value) and value >= 0 else None
    return observations


def gauge_evaluation(record, data, first, last, evidence):
    target = read_series(data, "GRDC", record["target"])
    nearest = read_series(data, "CAMELS", record["nearest"].removeprefix("camels_"))
    distinct = read_series(data, "CAMELS", record["distinct"].removeprefix("camels_"))
    aligned = []
    for day in sorted(target):
        if first <= day <= last:
            flows = (target[day], nearest.get(day - DAY), distinct.get(day - DAY))
            if all(v is not None for v in flows):
                aligned.append((day, *flows))
    row = {
        **record,
        "joint_days": len(aligned),
        "status": "eligible",
        "rho_nearest": "",
        "rho_distinct": "",
        "difference": "",
    }
    if len(aligned) < 365:
        row["status"] = "fewer_than_365_days"
        return row
    days, observed, pred_nearest, pred_distinct = zip(*aligned)
    if any(len(set(seq)) < 2 for seq in (observed, pred_nearest, pred_distinct)):
        row["status"] = "constant_series"
        return row
    ranked = [doubled_ranks(seq) for seq in (observed, pred_nearest, pred_distinct)]
    rho_nearest = correlation(ranked[0], ranked[1])
    rho_distinct = correlation(ranked[0], ranked[2])
    row.update(
        rho_nearest=rho_nearest,
        rho_distinct=rho_distinct,
        difference=rho_nearest - rho_distinct,
    )
    for day, observed_rank, near_rank, distinct_rank in zip(days, *ranked):
        evidence.writerow(
            (record["target"], day.isoformat(), observed_rank, near_rank, distinct_rank)
        )
    return row


def summarize(rows):
    eligible = [r for r in rows if r["status"] == "eligible"]
    differences = [r["difference"] for r in eligible]
    return {
        "targets_selected": len(rows),
        "targets_scored": len(eligible),
        "exclusions": {
            r["target"]: r["status"] for r in rows if r["status"] != "eligible"
        },
        "joint_gauge_days": sum(r["joint_days"] for r in eligible),
        "joint_days_per_scored_gauge_min": min(r["joint_days"] for r in eligible),
        "joint_days_per_scored_gauge_max": max(r["joint_days"] for r in eligible),
        "nearest_matches_national_id": sum(
            r["nearest"] == "camels_" + r["national_id"] for r in rows
        ),
        "median_nearest_correlation": median(r["rho_nearest"] for r in eligible),
        "median_distinct_correlation": median(r["rho_distinct"] for r in eligible),
        "median_paired_difference": median(differences),
        "same_station_higher": sum(x > 0 for x in differences),
        "ties": differences.count(0),
        "distinct_station_higher": sum(x < 0 for x in differences),
        "minimum_paired_difference": min(differences),
        "maximum_paired_difference": max(differences),
        "median_nearest_distance_km": median(float(r["km_open"]) for r in eligible),
        "median_distinct_distance_km": median(float(r["km_blocked"]) for r in eligible),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    protocol = json.loads((HERE / "protocol.json").read_text())
    first, last = map(date.fromisoformat, protocol["period"])
    args.out.mkdir(parents=True, exist_ok=True)
    with (HERE / "donors.csv").open(newline="") as file:
        donors = list(csv.DictReader(file))
    rank_path = args.out / "daily_ranks.csv.gz"
    with rank_path.open("wb") as raw, gzip.GzipFile(
        filename="", fileobj=raw, mode="wb", mtime=0
    ) as compressed, io.TextIOWrapper(
        compressed, encoding="ascii", newline=""
    ) as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(
            (
                "target",
                "date",
                "twice_rank_observed",
                "twice_rank_nearest",
                "twice_rank_distinct",
            )
        )
        rows = [gauge_evaluation(d, args.data, first, last, writer) for d in donors]
    with (args.out / "gauge_scores.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    result = json.dumps(summarize(rows), indent=2)
    (args.out / "summary.json").write_text(result + "\n")
    print(result)


if __name__ == "__main__":
    main()
