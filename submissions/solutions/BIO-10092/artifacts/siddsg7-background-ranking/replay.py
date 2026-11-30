"""Reproduce paired visibility-proxy diagnostics from two primary archives."""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction
import hashlib
import io
from itertools import combinations
import json
from pathlib import Path
from statistics import median
from zipfile import ZipFile


BRISTOL_CSV = "Grandon-Ojeda_et_al_data.csv"
BRISTOL_SHA = "bdd302fc692cfaea8f19bb0cce9481f5c32f7539b182143bfedba75ff7edfd29"
FIGSHARE_SHA = "349699e4d28cb5e6b3cfe79f5d4591a4b2ee1c3efc9f22ca282c8f681ffe85f8"
VIEWS = ("L", "avian.L", "ferret.L")
BACKGROUNDS = ("Nest", "Immediate", "Near")
PREDATORS = ("Peafowl", "Ferret")


def rows(data, expected_hash):
    if hashlib.sha256(data).hexdigest() != expected_hash:
        raise ValueError("Input SHA-256 does not match the archived version.")
    return list(csv.DictReader(io.StringIO(data.decode("utf-8-sig"), newline="")))


def sign(value):
    return int(value > 0) - int(value < 0)


def lightness(data):
    nests = defaultdict(list)
    for row in data:
        nests[row["photo"]].append(row)
    assert len(nests) == 88
    counts = defaultdict(Counter)
    traces = {}
    for photo, photo_rows in sorted(nests.items()):
        assert len(photo_rows) == 30
        assert len({row["item"] for row in photo_rows}) == 30
        location, = {row["location"] for row in photo_rows}
        eggs = sorted((r for r in photo_rows if r["type"] == "Egg"),
                      key=lambda r: r["item"])
        background = [r for r in photo_rows if r["type"] == "Background"]
        assert len(eggs) == 3 and len(background) == 27
        for view in VIEWS:
            values = [Fraction(row[view]) for row in eggs]
            patches = [Fraction(row[view]) for row in background]
            mean = sum(patches) / len(patches)
            center = median(patches)
            scores = {
                "distance_to_mean": [abs(value - mean) for value in values],
                "distance_to_median": [abs(value - center) for value in values],
                "mean_patch_distance": [
                    sum(abs(value - patch) for patch in patches) / len(patches)
                    for value in values
                ]
            }
            assert len(set(values)) == 3
            assert all(centered <= averaged for centered, averaged in zip(
                scores["distance_to_mean"], scores["mean_patch_distance"]
            ))
            for method, distances in scores.items():
                counter = counts[view, method, location]
                counter["nests"] += 1
                counter["brightest_is_strictly_best_match"] += (
                    distances[max(range(3), key=values.__getitem__)]
                    < sorted(distances)[1]
                )
                reversed_pairs = 0
                for i, j in combinations(range(3), 2):
                    direction = sign(values[i] - values[j]) * sign(distances[i] - distances[j])
                    if method != "mean_patch_distance":
                        reference = mean if method == "distance_to_mean" else center
                        midpoint_direction = sign(values[i] + values[j] - 2 * reference)
                        assert direction == midpoint_direction
                    counter[{1: "brighter_farther", -1: "brighter_closer", 0: "tied"}[direction]] += 1
                    reversed_pairs += direction == -1
                counter["nests_with_both_strict_directions"] += (
                    0 < reversed_pairs < 3
                    and len(set(values)) == len(set(distances)) == 3
                )
            if photo == "DSC_0230":
                traces[view] = {
                    "values_egg1_to_egg3": [float(value) for value in values],
                    "background_mean": float(mean),
                    "deviations_egg1_to_egg3": [
                        float(distance) for distance in scores["distance_to_mean"]
                    ]
                }
    return {
        "counts": [
            dict(view=view, metric=method, location=location, **dict(counter))
            for (view, method, location), counter in sorted(counts.items())
        ],
        "selected_photo": "DSC_0230",
        "example": traces
    }


def photo_mismatches(data):
    by_photo = defaultdict(dict)
    for row in data:
        if row["Zone"] == "Egg_Background":
            key = row["PredatorVision"], row["Background"]
            photo = row["Photo B"]
            assert key not in by_photo[photo]
            by_photo[photo][key] = row
    assert len(data) == 432 and len(by_photo) == 36
    counts = defaultdict(Counter)
    largest = {}
    example = {}
    for photo, rows_by_context in sorted(by_photo.items()):
        assert set(rows_by_context) == {(p, b) for p in PREDATORS for b in BACKGROUNDS}
        for metric in ("Colour", "Luminance", "PED"):
            values = {k: Fraction(row[metric]) for k, row in rows_by_context.items()}
            counts[metric]["photos"] += 1
            for left, right in combinations(BACKGROUNDS, 2):
                ordered = [sign(values[p, left] - values[p, right]) for p in PREDATORS]
                counts[metric]["paired_background_comparisons"] += 1
                counts[metric]["opposite_view_rank"] += ordered[0] * ordered[1] == -1
            best = [min(BACKGROUNDS, key=lambda b: values[p, b]) for p in PREDATORS]
            if metric == "Colour" and photo == "F030_2":
                example = {p: {b: float(values[p, b]) for b in BACKGROUNDS} for p in PREDATORS}
                assert best == ["Nest", "Immediate"]
            assert all(len({values[p, b] for b in BACKGROUNDS}) == 3 for p in PREDATORS)
            counts[metric]["different_best_background"] += best[0] != best[1]
            if metric == "PED":
                continue
            for predator in PREDATORS:
                margins = [values[predator, b] for b in BACKGROUNDS]
                for threshold in (1, 2, 3):
                    counts[metric][f"{predator}_straddles_{threshold}_JND"] += (
                        min(margins) < threshold < max(margins)
                    )
                gap = max(margins) - min(margins)
                if gap > largest.get((metric, predator), (Fraction(-1),))[0]:
                    largest[metric, predator] = (gap, photo, margins)
    return {
        "counts": {key: dict(val) for key, val in counts.items()},
        "chromatic_example_F030_2": example,
        "largest_within_photo_spread": [
            dict(metric=metric, vision=predator, photo=photo, spread=float(gap),
                 values=dict(zip(BACKGROUNDS, map(float, margins))))
            for (metric, predator), (gap, photo, margins) in sorted(largest.items())
        ]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bristol", type=Path, help="Official Bristol .zip or CSV")
    parser.add_argument("figshare", type=Path, help="Alothyqi's Nest_Modification..csv")
    args = parser.parse_args()
    if args.bristol.suffix == ".zip":
        with ZipFile(args.bristol) as archive:
            member, = [name for name in archive.namelist()
                       if name.rsplit("/", 1)[-1] == BRISTOL_CSV]
            bristol = archive.read(member)
    else:
        bristol = args.bristol.read_bytes()
    results = {
        "spain_eggs_and_background_patches": lightness(rows(bristol, BRISTOL_SHA)),
        "figshare_same_photo_comparisons": photo_mismatches(
            rows(args.figshare.read_bytes(), FIGSHARE_SHA)
        )
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
