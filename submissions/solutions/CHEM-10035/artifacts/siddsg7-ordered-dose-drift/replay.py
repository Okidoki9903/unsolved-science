"""Exact dose-order audit of the UCI 270 sensor archive."""

import argparse
import hashlib
import json
from collections import defaultdict
from decimal import Decimal
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile


ARCHIVE_SHA256 = "98fe3a30981a222dd4518fbcc3dddd45d5c0ce9b03ef6dc6fe5cf7a04cfbff5e"
FEATURES = ("raw_resistance_change", "normalized_resistance_change")
GASES = ("ethanol", "ethylene", "ammonia", "acetaldehyde", "acetone", "toluene")
QUANTILES = (5, 25, 50, 75, 95)


def read_archive(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Archive SHA-256 differs from the cited version")
    groups = defaultdict(list)
    rows_per_batch = []
    with ZipFile(path) as archive:
        for batch in range(1, 11):
            count = 0
            with archive.open(f"batch{batch}.dat") as stream:
                for line in stream:
                    label, *columns = line.decode("ascii").split()
                    gas_code, dose_text = label.split(";")
                    gas_index = int(gas_code) - 1
                    dose = Decimal(dose_text).normalize()
                    fields = [column.split(":") for column in columns]
                    assert 0 <= gas_index < len(GASES) and dose > 0
                    assert [int(key) for key, _ in fields] == list(range(1, 129))
                    values = tuple(
                        Decimal(value)
                        for i, (_, value) in enumerate(fields)
                        if i % 8 in (0, 1)
                    )
                    assert all(value.is_finite() for value in values)
                    groups[batch, GASES[gas_index], dose].append(values)
                    count += 1
            rows_per_batch.append(count)
    assert rows_per_batch == [445, 1244, 1586, 161, 197, 2300, 3613, 294, 470, 3600]
    return groups, rows_per_batch


def group_quantiles(rows):
    indices = [(percent * len(rows) + 99) // 100 - 1 for percent in QUANTILES]
    result = []
    for feature in zip(*rows, strict=True):
        ordered = sorted(feature)
        result.append(tuple(ordered[index] for index in indices))
    return result


def order(low_dose, high_dose, tail):
    if low_dose[4 - tail] < high_dose[tail]:
        return 1
    if high_dose[4 - tail] < low_dose[tail]:
        return -1
    return 0


def compare(groups, quantiles, minimum, exclude_batch_7):
    batches = [batch for batch in range(1, 11) if batch != 7 or not exclude_batch_7]
    support = defaultdict(set)
    for (batch, gas, dose), rows in groups.items():
        if len(rows) >= minimum:
            support[batch, gas].add(dose)
    result = {
        feature: {"comparisons": 0, "median_reversal": 0,
                  "central_50_reversal": 0, "central_90_reversal": 0}
        for feature in FEATURES
    }
    for first, second in combinations(batches, 2):
        for gas in GASES:
            shared = support[first, gas] & support[second, gas]
            for low, high in combinations(sorted(shared), 2):
                cells = ((first, gas, low), (first, gas, high),
                         (second, gas, low), (second, gas, high))
                for index, (a, b, c, d) in enumerate(
                    zip(*(quantiles[cell] for cell in cells), strict=True)
                ):
                    counts = result[FEATURES[index % 2]]
                    counts["comparisons"] += 1
                    for key, tail in (("median_reversal", 2),
                                      ("central_50_reversal", 1),
                                      ("central_90_reversal", 0)):
                        counts[key] += order(a, b, tail) * order(c, d, tail) == -1
    return result


def witness(groups, quantiles, gas, batch_pair, dose_pair, channel, feature):
    low, high = map(Decimal, dose_pair)
    index = 2 * channel + FEATURES.index(feature)
    cells = [(batch, gas, dose) for batch in batch_pair for dose in (low, high)]
    profiles = [
        {
            "batch": batch,
            "dose_ppmv": int(dose),
            "observations": len(groups[batch, gas, dose]),
            "nearest_rank_quantiles": [
                format(value, "f") for value in quantiles[batch, gas, dose][index]
            ],
        }
        for batch, _, dose in cells
    ]
    a, b, c, d = (quantiles[cell][index] for cell in cells)
    assert order(a, b, 1) * order(c, d, 1) == -1
    return {
        "gas": gas,
        "zero_based_channel": channel,
        "one_based_archive_feature": 1 + 8 * channel + FEATURES.index(feature),
        "feature": feature,
        "lower_bound_on_worst_relative_error": str(Fraction(high - low) / Fraction(high + low)),
        "profiles": profiles,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("uci_archive", type=Path)
    args = parser.parse_args()
    groups, batch_counts = read_archive(args.uci_archive)
    quantiles = {key: group_quantiles(rows) for key, rows in groups.items()}
    result = {
        "archive_sha256": ARCHIVE_SHA256,
        "rows_per_batch": batch_counts,
        "total_rows": sum(batch_counts),
        "batch_gas_dose_groups": len(groups),
        "quantile_percentiles": list(QUANTILES),
        "comparisons": [
            {"min_rows_per_cell": minimum, "exclude_batch_7": exclude,
             "features": compare(groups, quantiles, minimum, exclude)}
            for minimum in (5, 10, 20)
            for exclude in (False, True)
        ],
        "witnesses": [
            witness(groups, quantiles, "acetaldehyde", (2, 3), (100, 150), 1, FEATURES[1]),
            witness(groups, quantiles, "acetone", (2, 7), (150, 200), 1, FEATURES[1]),
            witness(groups, quantiles, "acetone", (3, 6), (125, 150), 12, FEATURES[0]),
        ],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
