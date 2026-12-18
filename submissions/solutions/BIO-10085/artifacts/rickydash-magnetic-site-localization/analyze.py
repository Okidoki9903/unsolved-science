"""Compute the finite-site magnetic localization bound, checks and chronological transfer."""

import argparse
import csv
import json
from itertools import combinations
from pathlib import Path
import numpy as np
from source import read, unit_vectors, geo_distances
from geometry import cap_solver, frontier, at_tolerance, strict_label_radius
from check_arrangement import geographic_caps, arrangement
from transfer import transfer


def write_json(p, obj):
    p.write_text(json.dumps(obj, indent=2, ensure_ascii=False, allow_nan=False) + "\n")


def run(source, dest):
    dest.mkdir(exist_ok=True, parents=True)
    sites, rows = read(source)
    points = unit_vectors(sites)
    cap = cap_solver(points)
    canonical = geographic_caps(points)
    with (dest / "site-years.csv").open("w", newline="") as f:
        w = csv.DictWriter(
            f,
            fieldnames=[*rows[0].keys(), "latitude", "longitude"],
            lineterminator="\n",
        )
        w.writeheader()
        for r in rows:
            w.writerow(
                {
                    **r,
                    "latitude": sites[r["index"]]["latitude"],
                    "longitude": sites[r["index"]]["longitude"],
                }
            )
    out = dict(
        census_site_years=len(rows),
        occupied_site_years=sum(r["hectares"] > 0 for r in rows),
        sites=sites,
        earth_radius_km=6371.0088,
        scenarios=[],
    )
    for only_occupied in [True, False]:
        data = [r for r in rows if not only_occupied or r["hectares"] > 0]
        for known in [True, False]:
            steps = frontier(data, known, cap)
            cases = []
            for eta in [0, 1, 2, 5, 10, 20, 50, 100, 200]:
                direct = arrangement(data, known, eta, canonical)
                predicted = at_tolerance(steps, eta)
                assert (
                    abs(direct["minimax_error_km"] - predicted["minimax_error_km"])
                    < 1e-6
                )
                cases.append(
                    dict(
                        radius_nT=eta,
                        **direct,
                        threshold_source_rows=predicted["source_rows"],
                    )
                )
            sensory = arrangement(data, known, 10, canonical, True)
            spec = [
                strict_label_radius(data, "known" if known else "unknown", three)
                for three in [False, True]
            ]
            first = steps[0]["threshold_nT"]
            assert abs(first - spec[0]["first_ambiguous_radius_nT"]) < 1e-12
            out["scenarios"].append(
                dict(
                    occupied_only=only_occupied,
                    year_available=known,
                    number_of_rows=len(data),
                    tolerance_grid=cases,
                    all_error_curve_breakpoints=steps,
                    first_ambiguity_HZ=spec[0],
                    first_ambiguity_with_geographic_north=spec[1],
                    reconstructed_from_F_I_at_10nT=sensory,
                )
            )
    occupied = [r for r in rows if r["hectares"] > 0]
    # The widest geographic pair whose same-year cue disks overlap at 10 nT.
    # Break equal geographic distances by the strongest (smallest separation) witness.
    eligible = []
    for a, b in combinations(occupied, 2):
        if a["year"] != b["year"] or a["index"] == b["index"]:
            continue
        d2 = (a["H"] - b["H"]) ** 2 + (a["Z"] - b["Z"]) ** 2
        if d2 <= 400:
            km = float(geo_distances(points[a["index"]], points[[b["index"]]])[0])
            eligible.append((km, -d2, a, b))
    km, negative_sq, a, b = max(eligible, key=lambda x: x[:2])
    dd = (-negative_sq) ** 0.5
    az = np.radians([a["D"], b["D"]])
    h = np.array([a["H"], b["H"]])
    ned = np.column_stack([h * np.cos(az), h * np.sin(az), [a["Z"], b["Z"]]])
    out["same_year_pair_witness_at_10nT"] = dict(
        rows=[a, b],
        geographic_distance_km=km,
        planar_field_distance_nT=dd,
        ambiguity_begins_nT=dd / 2,
        ambiguity_even_with_half_nT_rounding_upper_nT=(dd + np.sqrt(2)) / 2,
        field_distance_with_geographic_north_nT=float(np.linalg.norm(ned[0] - ned[1])),
    )
    # Repeat headline with the one longitude signed from external evidence omitted.
    filtered = [r for r in occupied if r["site"] != "Contepec"]
    out["omit_contepec_occupied_known_year_at_10nT"] = arrangement(
        filtered, True, 10, canonical
    )
    out["independent_disk_arrangement_comparisons"] = sum(
        len(s["tolerance_grid"]) for s in out["scenarios"]
    )
    write_json(dest / "localization.json", out)
    write_json(dest / "template-transfer.json", transfer(rows, sites, points))
    for obj in out["scenarios"]:
        print(
            obj["occupied_only"],
            obj["year_available"],
            [
                (r["radius_nT"], round(r["minimax_error_km"], 3))
                for r in obj["tolerance_grid"]
            ],
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("dest", type=Path)
    a = p.parse_args()
    run(a.source, a.dest)
