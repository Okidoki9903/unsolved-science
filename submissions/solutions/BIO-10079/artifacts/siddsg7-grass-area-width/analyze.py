#!/usr/bin/env python3
"""Exact area-versus-width controls on two published grass trait tables."""

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from decimal import Decimal
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from urllib.request import urlopen


BASE = ("https://raw.githubusercontent.com/smuel-tylor/grass-leaf-size-/"
        "51408f0ef2d3e3a4254ed2c3a5755c1e6b4755e5/")
SOURCES = {
    "grass-climate.csv": ("Kew/data.newclimate.csv",
                          "0b2a6fd87eca5a6b4635caa2f683376b76d1f69c43a742068e183726f38b2e3a"),
    "garden.csv": ("LA27/Grasses_27sp_traits.csv",
                   "460c8396fcb7c76ac988d2baef1df21a0f3950d95b37b251d30949f9b1b5d8a2"),
}


@dataclass(frozen=True)
class Grass:
    species: str
    pathway: str
    length: Decimal
    width: Decimal
    area: Decimal
    temperature: Decimal
    rain: Decimal


def read_rows(cache, name):
    relative, expected = SOURCES[name]
    target = cache / name
    if target.exists():
        data = target.read_bytes()
    else:
        with urlopen(BASE + relative, timeout=30) as response:
            data = response.read()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected byte fingerprint for {name}")
    if not target.exists():
        target.write_bytes(data)
    source = csv.DictReader(data.decode("utf-8").splitlines())
    rows = [Grass(row.get("GenusSpecies", row.get("Species")), row["C3C4"],
                  *(Decimal(row[column]) for column in ("LL", "LW", "LA", "MAT", "MAP")))
            for row in source]
    assert len({row.species for row in rows}) == len(rows)
    assert all(min(row.length, row.width, row.area, row.rain) > 0 for row in rows)
    return rows


def pair_orders(rows):
    comparable = Counter()
    reversed_order = Counter()
    for one, two in combinations(rows, 2):
        if one.width == two.width or one.area == two.area:
            continue
        opposite = (one.width > two.width) != (one.area > two.area)
        comparable["all"] += 1
        reversed_order["all"] += opposite
        if one.pathway == two.pathway:
            category = one.pathway
            comparable[category] += 1
            reversed_order[category] += opposite
            if (abs(one.temperature - two.temperature) <= 2
                    and 5 * max(one.rain, two.rain) <= 6 * min(one.rain, two.rain)):
                comparable["same_pathway_close_climate"] += 1
                reversed_order["same_pathway_close_climate"] += opposite
    return {key: {"comparable": count, "reversed": reversed_order[key]}
            for key, count in comparable.items()}


def top_decile(rows):
    nth = (len(rows) + 9) // 10
    width_boundary = sorted((row.width for row in rows), reverse=True)[nth - 1]
    area_boundary = sorted((row.area for row in rows), reverse=True)[nth - 1]
    width_list = {row.species for row in rows if row.width >= width_boundary}
    area_list = {row.species for row in rows if row.area >= area_boundary}
    return {"width_count": len(width_list), "area_count": len(area_list),
            "overlap": len(width_list & area_list),
            "width_boundary_cm": str(width_boundary), "area_boundary_cm2": str(area_boundary)}


def same_area_extreme(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row.area].append(row)
    extreme = []
    for area, group in groups.items():
        narrow = min(group, key=lambda row: row.width)
        wide = max(group, key=lambda row: row.width)
        extreme.append((wide.width / narrow.width, area, narrow, wide))
    ratio, area, narrow, wide = max(extreme, key=lambda item: item[:2])
    return {"area_cm2": str(area), "width_ratio": str(ratio),
            "lower_width": {"species": narrow.species, "cm": str(narrow.width)},
            "upper_width": {"species": wide.species, "cm": str(wide.width)},
            "best_worst_case_multiplicative_factor": str(ratio.sqrt())}


def threshold_tradeoff(rows, width, published_area):
    meets_width = [row for row in rows if row.width >= width]
    below_width = [row for row in rows if row.width < width]
    min_positive_area = min(row.area for row in meets_width)
    max_negative_area = max(row.area for row in below_width)
    membership = Counter((row.width >= width, row.area >= published_area) for row in rows)

    classified = defaultdict(Counter)
    for row in rows:
        classified[row.area][row.width >= width] += 1
    mixed = [counts for counts in classified.values() if len(counts) == 2]
    return {
        "width_threshold_cm": str(width), "published_eudicot_area_cm2": str(published_area),
        "width_positives": len(meets_width),
        "transferred_rule_false_positives": membership[False, True],
        "transferred_rule_false_negatives": membership[True, False],
        "best_area_cutoff_for_full_recall_cm2": str(min_positive_area),
        "minimum_false_positives_at_full_recall": sum(row.area >= min_positive_area
                                                     for row in below_width),
        "maximum_true_positives_at_zero_false_positives": sum(row.area > max_negative_area
                                                              for row in meets_width),
        "exact_area_values_with_both_labels": len(mixed),
        "minimum_errors_using_area_alone": sum(min(counts.values()) for counts in mixed),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    args = parser.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)

    global_rows = read_rows(args.cache, "grass-climate.csv")
    garden_rows = read_rows(args.cache, "garden.csv")
    assert len(global_rows) == 1752 and len(garden_rows) == 27
    assert all(row.area == row.length * row.width for row in global_rows)
    reported = [threshold_tradeoff(global_rows, Decimal(w), Decimal(a))
                for w, a in (("4.47", "30"), ("8.16", "100"))]
    assert [(x["width_positives"], x["transferred_rule_false_positives"],
             x["minimum_false_positives_at_full_recall"]) for x in reported] == [
                 (36, 409, 133), (4, 110, 26)]
    output = {
        "global": {"rows": len(global_rows), "pair_orders": pair_orders(global_rows),
                   "top_decile": top_decile(global_rows),
                   "same_area_extreme": same_area_extreme(global_rows),
                   "thermal_thresholds": reported},
        "common_garden": {"rows": len(garden_rows), "pair_orders": pair_orders(garden_rows),
                          "top_decile": top_decile(garden_rows)},
    }
    assert output["global"]["pair_orders"]["all"] == {"comparable": 1428457, "reversed": 183986}
    assert output["common_garden"]["pair_orders"]["all"] == {"comparable": 343, "reversed": 101}
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
