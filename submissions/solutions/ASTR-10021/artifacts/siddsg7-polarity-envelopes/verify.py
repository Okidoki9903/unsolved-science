#!/usr/bin/env python3
"""Compute exact classification counts under ARISE longitude and latitude rules."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path

import numpy as np
from openpyxl import load_workbook

HASHES = {
    "deduplicated": "0e95c09b22df95b8e4cca6430595b79ad0c2376c5e26c5bf4c761423f84df108",
    "all_rows": "6e6764301bed732f9d48e0c96657c2d5bf796cf4189f9efe04edd32efd8752ce",
}
SPLITS = (2078, 2225)
COLUMNS = ("CR", "Label", "Lat(pos)", "Lon(pos)", "Lat(neg)", "Lon(neg)", "Lat(whole)",
           "Flux(pos, Mx)", "Flux(neg, Mx)", "Di (G)", "Df(G)")


def read(path, dataset):
    assert sha256(path.read_bytes()).hexdigest() == HASHES[dataset]
    workbook = load_workbook(path, read_only=True, data_only=True)
    try:
        rows = iter(workbook.active.values)
        next(rows)  # prose note preceding the header
        header = next(rows)
        indices = [header.index(col) for col in COLUMNS]
        selected = [tuple(row[index] for index in indices) for row in rows if row[0] is not None]
    finally:
        workbook.close()
    values = np.asarray(selected, dtype=float)
    assert np.isfinite(values).all()
    assert len(set(zip(values[:, 0], values[:, 1]))) == len(values)
    assert (min(values[:, 0]), max(values[:, 0])) == (1909, 2303)
    return values.T


def classify(lat, oriented, offset=0):
    # North at the boundary itself is only a bookkeeping convention.
    return np.where(lat >= offset, 1, -1) != oriented


def envelope(lat, oriented, width):
    """Exact min and max counts over all common offsets in [-width,+width]."""
    baseline = int(sum(classify(lat, oriented)))
    current = int(sum(classify(lat, oriented, -width)))
    changes = Counter()
    for latitude, sign in zip(lat, oriented):
        if -width <= latitude < width:
            changes[float(latitude)] += int(sign)
    possible = [current]
    for change in sorted(changes):
        current += changes[change]
        possible.append(current)
    assert current == sum(classify(lat, oriented, width))
    # Recheck using independent evaluation at actual interval representatives.
    states = sorted({-width, width, *changes})
    grid = states + [(a + b) / 2 for a, b in zip(states, states[1:])]
    counts = [int(sum(classify(lat, oriented, point))) for point in grid]
    assert (min(possible), max(possible)) == (min(counts), max(counts))
    assert min(possible) <= baseline <= max(possible)
    return [min(possible), max(possible)]


def summarize(values):
    cr, label, lat_pos, lon_pos, lat_neg, lon_neg, lat, plus, minus, initial, final = values
    assert min(plus) > 0 and max(minus) < 0
    cycle = 23 + (cr >= SPLITS[0]).astype(int) + (cr >= SPLITS[1]).astype(int)
    north_expected = np.where(cycle % 2, 1, -1)
    direct = lon_pos - lon_neg
    wrapped = (direct + 180) % 360 - 180
    west = np.sign(wrapped)
    assert np.array_equal(west, np.sign(np.sin(np.deg2rad(direct))))
    projected = abs(wrapped) * np.cos(np.radians(lat))
    oriented = west * north_expected
    known = (abs(wrapped) > 1e-10) & (abs(abs(wrapped) - 180) > 1e-10) & (lat != 0)
    anti = classify(lat, oriented)
    season_clear = np.minimum(abs(cr - SPLITS[0]), abs(cr - SPLITS[1])) > 13
    same_side = np.sign(lat_pos) == np.sign(lat_neg)
    scale = np.where(cr >= 2097, 1.36, 1)
    coupled_balance = np.minimum(plus, -minus) / np.maximum(plus, -minus)

    def count(mask):
        mask = mask & known
        return {"n": int(sum(mask)), "anti": int(sum(mask & anti))}

    groups = {}
    for c in (23, 24, 25):
        groups[str(c)] = count(cycle == c)
    shared, grouped, rotations = {}, {}, {}
    quality = known & season_clear & (projected >= 1)
    for width in (1, 3, 5):
        shared[str(width)] = envelope(lat[quality], oriented[quality], width)
        grouped[str(width)] = [
            sum(extreme)
            for extreme in zip(*(envelope(lat[quality & (cycle == c)],
                                           oriented[quality & (cycle == c)], width)
                                 for c in (23, 24, 25)))
        ]
        rotations[str(width)] = [
            sum(extreme)
            for extreme in zip(*(envelope(lat[quality & (cr == r)],
                                           oriented[quality & (cr == r)], width)
                                 for r in np.unique(cr[quality])))
        ]
    fixed = {}
    for offset in (-5, -3, -1, 1, 3, 5):
        new = classify(lat, oriented, offset)
        fixed[str(offset)] = {
            "reference_anti_to_hale": int(sum(quality & anti & ~new)),
            "reference_hale_to_anti": int(sum(quality & ~anti & new)),
        }
    stable = quality & (abs(lat) > 5)
    robust_centroids = stable & (abs(lat_pos) > 5) & (abs(lat_neg) > 5) & same_side
    model_field = {}
    for c in (23, 24, 25):
        mask = stable & (cycle == c)
        expected_dipole_sign = -north_expected
        result = count(mask)
        bad = mask & anti
        result["anti_with_expected_final_dipole_sign"] = int(
            sum(bad & (np.sign(final) == expected_dipole_sign))
        )
        for field_name, field in (("initial", initial), ("final", final)):
            result[f"anti_share_abs_{field_name}_dipole"] = float(
                sum(abs(field[bad]) * scale[bad]) / sum(abs(field[mask]) * scale[mask])
            )
        model_field[str(c)] = result
    quality_cases = {
        f"projected_separation_at_least_{gap:g}_degrees": count(projected >= gap)
        for gap in (0.25, 0.5, 1, 2, 4)
    }
    return {
        "source_row_count": len(cr),
        "longitude_seam_order_changes": int(sum(known & (np.sign(direct) != west))),
        "unclassified": len(cr) - int(sum(known)),
        "baseline": count(known),
        "baseline_by_cycle": groups,
        "rolloff_by_longitude_separation": quality_cases,
        "outside_transition_band_and_longitude_cut": count(quality),
        "shared_offset_range": shared,
        "offset_range_if_free_for_each_cycle": grouped,
        "offset_range_if_free_for_each_rotation": rotations,
        "paired_fixed_cut_classifications": fixed,
        "absolute_latitude_gt_5": count(stable),
        "both_polarity_centroids_outside_5_and_same_hemisphere": count(robust_centroids),
        "both_centroids_and_flux_balance_at_least_half": count(
            robust_centroids & (coupled_balance >= 0.5)
        ),
        "calibrated_dipole_summary_on_absolute_latitude_gt_5": model_field,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deduplicated", type=Path)
    parser.add_argument("all_rows", type=Path)
    args = parser.parse_args()
    outputs = {}
    for dataset in HASHES:
        outputs[dataset] = summarize(read(getattr(args, dataset), dataset))
    print(json.dumps({"inputs_sha256": HASHES, "results": outputs}, indent=2))


if __name__ == "__main__":
    main()
