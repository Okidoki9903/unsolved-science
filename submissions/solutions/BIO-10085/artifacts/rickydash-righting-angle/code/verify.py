#!/usr/bin/env python3
"""Independent original-XLSX XML and circular arithmetic verification.

Does not import the extraction or analysis modules. NumPy is used only for the
large resampling check; point estimates use Python's math/statistics modules.
"""

import argparse
import csv
import datetime as dt
import hashlib
import json
import math
from pathlib import Path
import statistics
import xml.etree.ElementTree as ET
import zipfile
import numpy as np

NS = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
EXPECTED_SOURCE_SHA = "ad035502429ff44f4f52957c0b2ea904b695adae295d8531b72740d88b6b547c"


def close(a, b, tol=1e-9):
    assert abs(a - b) < tol, (a, b)


def bearing(values):
    return (
        math.degrees(
            math.atan2(
                math.fsum(math.sin(math.radians(v)) for v in values),
                math.fsum(math.cos(math.radians(v)) for v in values),
            )
        )
        % 360
    )


def distance(a, b):
    # Different expression from analyze.error; distance on the unit circle.
    return math.degrees(math.acos(max(-1.0, min(1.0, math.cos(math.radians(a - b))))))


def xml_sheet(z, number):
    shared = []
    if "xl/sharedStrings.xml" in z.namelist():
        for item in ET.fromstring(z.read("xl/sharedStrings.xml")).findall("m:si", NS):
            shared.append("".join(t.text or "" for t in item.iterfind(".//m:t", NS)))
    out = {}
    root = ET.fromstring(z.read(f"xl/worksheets/sheet{number}.xml"))
    for c in root.findall(".//m:c", NS):
        v = c.find("m:v", NS)
        if v is None or v.text is None:
            continue
        out[c.attrib["r"]] = (
            shared[int(v.text)] if c.attrib.get("t") == "s" else float(v.text)
        )
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--source", type=Path)
    ap.add_argument("--duplicate-source", type=Path)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    rows = list(csv.DictReader((args.root / "data/animal_orientations.csv").open()))
    report = json.loads((args.root / "results/results.json").read_text())
    predictions = list(
        csv.DictReader((args.root / "results/heldout_predictions.csv").open())
    )
    assert len(rows) == 51
    by_id = {r["animal_id"]: r for r in rows}
    done = []
    if args.source:
        raw = args.source.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == EXPECTED_SOURCE_SHA
        if args.duplicate_source:
            assert raw == args.duplicate_source.read_bytes()
        with zipfile.ZipFile(args.source) as z:
            master, data, original_stats = [xml_sheet(z, k) for k in [1, 2, 3]]
        for i in range(3, 54):
            r = by_id[master[f"A{i}"]]
            assert int(r["master_row"]) == i
            assert r["sex"] == master.get(f"B{i}", "")
            assert r["temperature_source_label"] == master.get(f"H{i}", "")
            for letter, key in [
                ("E", "south_deg"),
                ("F", "destination_deg"),
                ("G", "north_deg"),
                ("I", "followup_north_deg"),
            ]:
                value = master.get(f"{letter}{i}")
                assert (float(r[key]) if r[key] else None) == value
            for letter, key in [("C", "capture_date"), ("D", "death_date")]:
                value = master.get(f"{letter}{i}")
                expected = (
                    (dt.datetime(1899, 12, 30) + dt.timedelta(days=value)).isoformat()
                    if value is not None
                    else ""
                )
                assert r[key] == expected
        for i in range(5, 32):
            r = by_id[data[f"B{i}"]]
            for letter, key in [
                ("D", "south_deg"),
                ("E", "destination_deg"),
                ("F", "north_deg"),
                ("H", "followup_north_deg"),
            ]:
                assert (float(r[key]) if r[key] else None) == data.get(f"{letter}{i}")
        assert original_stats["A20"] == "V Test (V; expected mean 0.00°)"
        for i, k in enumerate(
            ["south_complete", "destination_complete", "north_complete"]
        ):
            col = "BCD"[i]
            q = report["complete_case_conditions"][k]
            close(q["mean_deg"], float(original_stats[f"{col}8"].strip("°")), 0.00051)
            close(q["resultant_length"], original_stats[f"{col}9"], 0.00051)
            close(
                report["archived_v_test_symmetry"][i]["recalculated_u"],
                original_stats[f"{col}21"],
                0.00051,
            )
        done += [
            "51 Master rows and all measurement/date/status fields match independent XLSX XML parsing",
            "27 Data-sheet rows agree; published 23-animal means, lengths and V scores reproduced to source rounding",
        ]

    score_rows = []
    initial_rows = [r for r in rows if r["south_deg"]]
    assert len(predictions) == len(initial_rows) == 27
    for r, p in zip(initial_rows, predictions):
        assert r["animal_id"] == p["animal_id"]
        train = [
            float(other["north_deg"])
            for other in rows
            if other["animal_id"] != r["animal_id"] and other["north_deg"]
        ]
        mu = bearing(train)
        close(mu, float(p["compass_prediction_deg"]))
        obs = float(r["south_deg"])
        values = [distance(obs, mu), distance(obs, -mu), distance(obs, 0)]
        for v, key in zip(
            values, ["compass_error_deg", "opposite_error_deg", "upright_error_deg"]
        ):
            close(v, float(p[key]), 1e-6)
        score_rows.append(values)
    primary = report["primary_heldout"]
    for j, key in enumerate(["compass", "opposite_lateral", "upright"]):
        close(
            statistics.mean(r[j] for r in score_rows),
            primary["mean_absolute_error_deg"][key],
            1e-7,
        )
    done.append(
        "27 held-out predictions and 81 losses independently recomputed with math.atan2/acos"
    )

    # Independent real-valued bootstrap implementation, 1000-row rather than
    # 5000-row batches. All bootstrap copies of each target are excluded.
    south = np.array([float(r["south_deg"]) for r in initial_rows])
    north = np.array(
        [float(r["north_deg"]) if r["north_deg"] else np.nan for r in initial_rows]
    )
    c, s = np.zeros(len(north)), np.zeros(len(north))
    valid = np.isfinite(north)
    c[valid], s[valid] = (
        np.cos(np.radians(north[valid])),
        np.sin(np.radians(north[valid])),
    )
    rng = np.random.default_rng(10085)
    b = []
    reps = report["bootstrap_replicates"]
    for start in range(0, reps, 1000):
        w = rng.multinomial(27, np.repeat(1 / 27, 27), size=min(1000, reps - start))
        xx = (w @ c)[:, None] - w * c
        yy = (w @ s)[:, None] - w * s
        mu = np.rad2deg(np.arctan2(yy, xx))
        # atan2(sin delta, cos delta) is another circular-distance formulation.
        values = []
        for pred in [mu, -mu, np.zeros_like(mu)]:
            delta = np.radians(south[None, :] - pred)
            loss = np.abs(np.rad2deg(np.arctan2(np.sin(delta), np.cos(delta))))
            values.append(np.sum(w * loss, axis=1) / 27)
        b.append(np.column_stack(values))
    b = np.concatenate(b)
    for j, key in enumerate(["compass", "opposite_lateral", "upright"]):
        for got, expected in zip(
            np.quantile(b[:, j], [0.025, 0.975]),
            primary["bootstrap_95pct_mae_deg"][key],
        ):
            close(got, expected)
    for column, key in [
        (1, "opposite_minus_compass_95pct_deg"),
        (2, "upright_minus_compass_95pct_deg"),
    ]:
        for got, expected in zip(
            np.quantile(b[:, column] - b[:, 0], [0.025, 0.975]), primary[key]
        ):
            close(got, expected)
    done.append(
        f"All primary confidence intervals match independent {reps:,}-replicate weighted refit"
    )

    g = {}
    for label, name in [("Winter", "cold"), ("Fall", "fall_control")]:
        assigned = [r for r in rows if r["temperature_source_label"] == label]
        observed = [r for r in assigned if r["followup_north_deg"]]
        changes = [
            math.sin(math.radians(float(r["followup_north_deg"])))
            - math.sin(math.radians(float(r["north_deg"])))
            for r in observed
        ]
        q = report["temperature_groups"][name]
        assert (
            len(assigned) == q["assigned_in_workbook"]
            and len(observed) == q["observed_followups"]
        )
        close(statistics.mean(changes), q["mean_lateral_change"])
        missing = [r for r in assigned if not r["followup_north_deg"]]
        bounds = [
            (
                sum(changes)
                + sum(
                    end - math.sin(math.radians(float(r["north_deg"]))) for r in missing
                )
            )
            / len(assigned)
            for end in [-1, 1]
        ]
        for got, expected in zip(bounds, q["hypothetical_missing_heading_bounds"]):
            close(got, expected)
        g[name] = statistics.mean(changes)
    close(
        g["cold"] - g["fall_control"],
        report["temperature_observed_difference"]["cold_minus_control_lateral_change"],
    )
    done.append(
        "Original 12/11 assignments, 10/4 follow-ups, paired temperature changes and extreme missing-heading bounds agree"
    )
    assert report["denominators"] == dict(
        listed_animals=51,
        initial_headings=27,
        three_field_complete=23,
        later_headings=14,
        attempted_trial_log_available=False,
    )
    result = dict(
        status="PASS",
        checks=done,
        primary_bootstrap_replicates=reps,
        source_workbook_sha256=EXPECTED_SOURCE_SHA if args.source else None,
        input_csv_sha256=hashlib.sha256(
            (args.root / "data/animal_orientations.csv").read_bytes()
        ).hexdigest(),
    )
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
