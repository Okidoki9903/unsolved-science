"""Analyze a verified CellBench 384-well RNA-mixture layout and both archived count matrices."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import numpy as np

from design import analyze_design
from fetch import sources
from responses import quantification, fitted_position_profile, paired_rectangles
from sources import PROTOCOLS, read


def save_json(directory, name, value):
    (directory / name).write_text(json.dumps(value, indent=2, allow_nan=False) + "\n")


def save_csv(directory, name, values):
    with (directory / name).open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(values[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(values)


def main(data, directory):
    for entry in sources():
        if (
            hashlib.sha256((data / entry["name"]).read_bytes()).hexdigest()
            != entry["sha256"]
        ):
            raise ValueError(f"Source checksum differs for {entry['name']}")
    with (data / "RNAmix_design.csv").open() as handle:
        plan = list(csv.DictReader(handle))
    metadata = {}
    plates = {}
    response = {}
    for protocol in PROTOCOLS:
        genes, counts, meta = read(data, protocol)
        assert counts.min() >= 0
        plate, medians = quantification(genes, counts, meta)
        assert len(plate) == len(meta)
        metadata[protocol] = meta
        plates[protocol] = plate
        response[protocol] = {
            "retained_wells": len(meta),
            "retained_features": len(genes),
            "endogenous_features": sum(str(g).startswith("ENSG") for g in genes),
            "ERCC_features": sum(str(g).startswith("ERCC") for g in genes),
            "deposited_minus_metadata_totals_range": [
                int(f(counts.sum(1) - np.array([int(x["total_count_per_cell"]) for x in meta])))
                for f in (np.min, np.max)
            ],
            "dose_medians": medians,
            "endogenous_log2_position_sensitivity": fitted_position_profile(
                plate, "log_endogenous"
            ),
            "ERCC_log2_position_sensitivity": fitted_position_profile(
                plate, "log_ERCC"
            ),
        }
    layout = analyze_design(plan, metadata)
    shared = set.intersection(*(set(plate) for plate in plates.values()))
    contrasts = paired_rectangles(plates, plan)
    moves = [
        dict(grouping=grouping, **item)
        for grouping, value in layout.items()
        for item in value["correction"]["changes"]
    ]
    for grouping, expected in (("composition", 10), ("preparation", 11)):
        current = layout[grouping]
        assert current["correction"]["changed"] == expected
        for original in current["as_planned"].values():
            assert original["deficit"] + 1 == expected
        for retained in current["retained"].values():
            assert all(
                v["deficit"] == 0
                for v in retained["hypothetical_same_retained_positions"].values()
            )
    assert (
        len({(v["group1"], v["group2"], v["low_pg"], v["high_pg"]) for v in contrasts})
        == 132
    )
    assert len(shared) == 296
    directory.mkdir(parents=True, exist_ok=True)
    save_json(directory, "design-identifiability.json", layout)
    save_json(
        directory,
        "dose-responses.json",
        {"shared_positions": len(shared), "protocols": response},
    )
    save_csv(directory, "well-reassignments.csv", moves)
    save_csv(directory, "matched-rectangles.csv", contrasts)
    print(
        f"Verified {len(plan)} planned wells, {len(shared)} shared positions and 132 comparisons."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    main(args.sources, args.output)
