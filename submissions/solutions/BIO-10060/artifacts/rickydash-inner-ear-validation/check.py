"""Reproduce both landmark studies, validate historical R outputs, and evaluate held-out habitats."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

import numpy as np

from fetch import ARCHIVES
from fossils import fossil_checks
from permutations import label_control
from shapes import read_data, centered_unit, rotate
from validation import historical_scores, expanded_cross_validation


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def write_csv(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def compare_archives(geometry, ecologies):
    shared = sorted(geometry[2017].keys() & geometry[2018].keys())
    rows = []
    for name in shared:
        a, b = geometry[2017][name], geometry[2018][name]
        assert ecologies[2017][name] == ecologies[2018][name]
        raw = float(np.max(abs(a - b)))
        align = 0.0
        if raw:
            ar = centered_unit(a)
            br = centered_unit(b)
            align = float(np.linalg.norm(rotate(np.array([br]), ar)[0] - ar))
        rows.append(
            dict(
                code=name,
                species=ecologies[2017][name]["species"],
                habitat=ecologies[2017][name]["ecology"],
                identical_raw_landmarks=raw == 0,
                maximum_raw_coordinate_difference=raw,
                unit_shape_distance_after_rotation=align,
            )
        )
    return rows


def check(data, out):
    out.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parent
    geometry, ecologies = {}, {}
    all_hist, all_cv = [], []
    summaries, perms, fields, fossils = {}, {}, {}, {}
    for year, (_, _, _, expected) in ARCHIVES.items():
        p = data / f"palci-{year}.zip"
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Archive checksum mismatch for {year}")
        ids, raw, eco, arch, trees = read_data(p, year)
        geometry[year] = dict(zip(ids, raw))
        ecologies[year] = eco
        rows, summary, features, lab = historical_scores(ids, raw, eco, arch)
        with (root / "validation" / f"historical-{year}.csv").open() as f:
            archived = list(csv.DictReader(f))
        for a, b in zip(rows, archived, strict=True):
            assert a["specimen"] == b["ID"] and all(
                a[key] == b[key] for key in ("ecology", "apparent", "leave_one_out")
            )
        all_hist.extend(dict(year=year, **r) for r in rows)
        summary["historical_R_predictions_matched"] = 2 * len(rows)
        summaries[year] = summary
        perms[year] = label_control(features, lab, 20261202 + year)
        for extant in (False, True):
            panel = "living_only" if extant else "all_labelled"
            name = f"{year}_{panel}"
            rows, scores = expanded_cross_validation(
                ids, raw, eco, trees, extant_only=extant
            )
            all_cv.extend(dict(year=year, panel=panel, **r) for r in rows)
            fields[name] = scores
            keep = [i for i, c in enumerate(ids) if not extant or c != "Platec"]
            fossils[name] = fossil_checks([ids[i] for i in keep], raw[keep], eco)
    overlap = compare_archives(geometry, ecologies)
    write_csv(out / "archive-overlap.csv", overlap)
    write_csv(out / "historical-classifications.csv", all_hist)
    write_csv(out / "held-out-habitats.csv", all_cv)
    save(out / "historical-accuracy.json", summaries)
    save(out / "label-permutations.json", perms)
    save(out / "phylogenetic-validation.json", fields)
    save(out / "fossil-predictions.json", fossils)
    from figure import draw

    draw(summaries, perms, fields, out)
    print(
        f"{len(all_hist)} reference records, {2 * len(all_hist)} historical R decisions, {len(all_cv)} held-out predictions"
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path)
    ap.add_argument("output", type=Path)
    a = ap.parse_args()
    check(a.data, a.output)
