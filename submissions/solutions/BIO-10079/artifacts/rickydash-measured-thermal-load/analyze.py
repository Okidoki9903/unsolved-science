"""Within-plant and within-city evidence on leaf area and measured thermal load."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
import csv
import json
from pathlib import Path
import sys
from bounds import simple_bounds, solve
from data import read


def slope_sign(x):
    return int(x > 0) - int(x < 0)


def pairs(records, endpoint):
    out = []
    for a, b in combinations(records, 2):
        if a["block"] != b["block"]:
            continue
        a, b = sorted((a, b), key=lambda v: v["area"])
        dt = abs(a["minute"] - b["minute"]) if "minute" in a else None
        out.append(
            {
                "block": a["block"],
                "smaller_id": a["id"],
                "larger_id": b["id"],
                "area_ratio": b["area"] / a["area"],
                "temperature_difference_C": b[endpoint] - a[endpoint],
                "minutes_apart": dt,
                "equal_area": a["area"] == b["area"],
            }
        )
    return out


def count(rows):
    counts = Counter()
    for p in rows:
        if p["equal_area"]:
            counts["tied_area"] += 1
            continue
        d = p["temperature_difference_C"]
        counts["higher" if d > 0 else "lower" if d < 0 else "tied_temperature"] += 1
    return {k: counts[k] for k in ["higher", "lower", "tied_temperature", "tied_area"]}


def main(source, dest):
    costa, urban, missing = read(source)
    config = {
        "costa_thermal_excess": (costa, "excess"),
        "urban_maximum": (urban, "maximum"),
        "costa_lower_reading": (costa, "lower_reading"),
        "costa_upper_reading": (costa, "upper_reading"),
        "urban_thermal_risk": (urban, "risk"),
    }
    summary = {}
    witnesses = {}
    pair_table = []
    deletions = []
    for name, (records, outcome) in config.items():
        residual, certificate = solve(records, outcome)
        separate, constant = simple_bounds(records, outcome)
        assert separate <= residual <= constant
        margins = pairs(records, outcome)
        byblock = defaultdict(list)
        for row in margins:
            byblock[row["block"]].append(row)
            pair_table.append({"endpoint": name, **row})
        block_signs = Counter()
        for group in byblock.values():
            stats = count(group)
            sign = slope_sign(stats["higher"] - stats["lower"])
            block_signs[{1: "higher", -1: "lower", 0: "tied"}[sign]] += 1
        equal_time = [
            p
            for p in margins
            if p["minutes_apart"] is not None and p["minutes_apart"] <= 5
        ]
        summary[name] = {
            "records": len(records),
            "blocks": len(byblock),
            "all_pairs": count(margins),
            "twofold_or_larger": count([p for p in margins if p["area_ratio"] >= 2]),
            "within_five_minutes": count(equal_time)
            if "minute" in records[0]
            else None,
            "majority_by_block": dict(sorted(block_signs.items())),
            "best_constant_within_blocks_C": float(constant),
            "best_separate_monotone_within_blocks_C": float(separate),
            "best_shared_monotone_plus_block_intercepts_C": float(residual),
        }
        witnesses[name] = certificate
        if name in ("costa_thermal_excess", "urban_maximum"):
            level = "block" if name.startswith("costa") else "site"
            vals = []
            for gone in sorted({r[level] for r in records}):
                keep = [r for r in records if r[level] != gone]
                value, _ = solve(keep, outcome)
                vals.append(value)
                deletions.append(
                    {
                        "endpoint": name,
                        "omitted": gone,
                        "error_C": float(value),
                        "error_fraction": str(value),
                    }
                )
            summary[name]["leave_one_block_or_city_out_error_range_C"] = [
                float(min(vals)),
                float(max(vals)),
            ]
    # Area and leaf endpoints were measured on the same individual leaf in Costa Rica.
    allpairs = pairs(costa, "excess")
    raw = {r["id"]: r for r in costa}
    net = Counter()
    for pair in allpairs:
        if pair["equal_area"]:
            continue
        a = raw[pair["smaller_id"]]
        b = raw[pair["larger_id"]]
        sg = [slope_sign(b[k] - a[k]) for k in ["lower_reading", "upper_reading"]]
        net[
            "both_higher"
            if sg == [1, 1]
            else "both_lower"
            if sg == [-1, -1]
            else "mixed_or_tied"
        ] += 1
    result = {
        "outcomes": summary,
        "both_leaf_measurements_agree": dict(sorted(net.items())),
        "missing_area_ids": missing,
        "costa_excess_matches_published": all(
            r["excess"] == r["published_excess"] for r in costa
        ),
        "urban_risk_matches_negative_reported_margin": all(
            r["risk"] == r["published_risk"] for r in urban
        ),
    }
    dest.mkdir(parents=True, exist_ok=True)
    for name, data in (
        ("summary.json", result),
        ("sharp-certificates.json", witnesses),
    ):
        (dest / name).write_text(json.dumps(data, indent=2) + "\n")
    for name, data in (
        ("within-block-pairs.csv", pair_table),
        ("cluster-deletions.csv", deletions),
    ):
        with (dest / name).open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=data[0], lineterminator="\n")
            w.writeheader()
            w.writerows(data)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
