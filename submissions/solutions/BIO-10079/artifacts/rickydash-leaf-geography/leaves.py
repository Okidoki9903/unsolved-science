"""Compare site upper leaf-size quantiles across spatial blocks in the Wright compilation."""

import argparse
import csv
from collections import defaultdict
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from urllib.request import urlopen

import numpy as np


FILES = {
    "wright-guo.csv": (
        "https://raw.githubusercontent.com/KarinaGuo/Machine_Learning_in_Computer_Vision_for_Leaf_Traits/"
        "8992f28a2795d878ccc848bce63aeea845b4fd18/Data/Wrights_data_v2.csv",
        "2a9d957c364a7e15121bdaae33b0c4b3344e8e79092107b64ea7ae1601326edb",
    ),
    "wright-uhm.csv": (
        "https://raw.githubusercontent.com/uhm-biostats/biol220-labs/"
        "f6e4a46286f4c33669c88a42e375d6bb6f91c358/data/wright_etal_2017.csv",
        "bf69151793acfec3beda9087507b17f5d6304eccb8d39e1b93a3218edfddac6e",
    ),
}
COMMON = {
    "Genus species": "genus_species",
    "Family": "family",
    "TaxonGroup": "group",
    "Growth form": "growth_form",
    "Leaf size (cm2)": "leafsize_cm2",
    "Latitude": "latitude",
    "Longitude": "longitude",
    "Elevation (m)": "elevation_m",
    "MAT": "MAT",
    "MAP": "MAP",
    "PPTgs": "PPTgs",
    "RADann": "RADann",
}
PREDICTORS = ["Latitude", "Longitude", "MAT", "MAP", "TCM", "MIann"]
MODELS = ["constant", "latitude", "annual_climate", "cold_moisture"]
EARTH_KM = 6371.0088


def table(path, encoding):
    with path.open(newline="", encoding=encoding) as f:
        return list(csv.DictReader(f))


def write_table(path, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def read_sources(cache):
    cache.mkdir(parents=True, exist_ok=True)
    for name, (url, digest) in FILES.items():
        path = cache / name
        if not path.exists():
            with urlopen(url, timeout=60) as response:
                data = response.read()
            if sha256(data).hexdigest() != digest:
                raise ValueError("Unexpected download checksum for " + name)
            path.write_bytes(data)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("Unexpected cached checksum for " + name)
    expanded = table(cache / "wright-guo.csv", "cp1252")
    reduced = table(cache / "wright-uhm.csv", "utf-8-sig")
    if len(expanded) != len(reduced) or not all(
        x[left] == y[right]
        for x, y in zip(expanded, reduced)
        for left, right in COMMON.items()
    ):
        raise ValueError("CSV distributions disagree in their common fields.")
    return expanded


def sites_from_rows(
    rows, *, simple=False, separate_coordinates=False, unique_species=False
):
    grouped = defaultdict(list)
    for row in rows:
        site = row["Site number"]
        if separate_coordinates:
            site += "@" + ",".join(row[k] for k in PREDICTORS[:2])
        grouped[site].append(row)
    species_sites = defaultdict(set)
    for site, group in grouped.items():
        for row in group:
            if row["Leaf size (cm2)"] and (not simple or row["Compound_Simple"] == "S"):
                species_sites[row["Genus species"].casefold().strip()].add(site)
    sites = []
    conflicts = {}
    duplicates = 0
    for site, group in sorted(grouped.items()):
        varying = [k for k in PREDICTORS if len({r[k] for r in group}) != 1]
        if varying:
            conflicts[site] = varying
            continue
        if any(not group[0][k] for k in PREDICTORS):
            continue
        data = {k: float(group[0][k]) for k in PREDICTORS}
        if data["MAP"] <= 0 or data["MIann"] <= 0:
            continue
        species_values = defaultdict(list)
        for r in group:
            if simple and r["Compound_Simple"] != "S":
                continue
            species = r["Genus species"].casefold().strip()
            if unique_species and len(species_sites[species]) != 1:
                continue
            if r["Leaf size (cm2)"] and float(r["Leaf size (cm2)"]) > 0:
                species_values[species].append(float(r["Leaf size (cm2)"]))
        duplicates += sum(len(values) - 1 for values in species_values.values())
        if species_values:
            areas = np.array([np.median(v) for v in species_values.values()])
            data.update(site=site, log_area=np.sort(np.log10(areas)), n=len(areas))
            lat_tile = int(np.floor((data["Latitude"] + 90) / 20))
            lon_tile = int(np.floor(((data["Longitude"] + 180) % 360) / 30))
            data["tile"] = f"{lat_tile}:{lon_tile}"
            sites.append(data)
    return sites, conflicts, duplicates


def haversine(lat, lon):
    lat = np.radians(lat)
    lon = np.radians(lon)
    term = np.sin((lat[:, None] - lat) / 2) ** 2
    term += np.cos(lat[:, None]) * np.cos(lat) * np.sin((lon[:, None] - lon) / 2) ** 2
    return 2 * EARTH_KM * np.arcsin(np.sqrt(np.clip(term, 0, 1)))


def design(model, predictors, train):
    lat, _, annual_t, rain, cold_t, moisture = predictors.T
    if model == "constant":
        return np.ones((len(lat), 1))
    if model == "latitude":
        raw = np.abs(lat)[:, None]
    elif model == "annual_climate":
        raw = np.column_stack([annual_t, np.log10(rain)])
    else:
        raw = np.column_stack([cold_t, np.log10(moisture)])
    z = (raw - raw[train].mean(axis=0)) / raw[train].std(axis=0)
    interaction = z[:, 0] ** 2 if model == "latitude" else np.prod(z, axis=1)
    return np.column_stack([np.ones(len(z)), z, interaction])


def spatial_forecast(sites, min_species, q):
    eligible = [s for s in sites if s["n"] >= min_species]
    y = np.array([np.quantile(s["log_area"], q) for s in eligible])
    predictors = np.array([[s[k] for k in PREDICTORS] for s in eligible])
    tiles = np.array([s["tile"] for s in eligible])
    distances = haversine(predictors[:, 0], predictors[:, 1])
    results = []
    for tile in sorted(set(tiles)):
        test = np.flatnonzero(tiles == tile)
        train = np.flatnonzero((tiles != tile) & (distances[:, test].min(axis=1) > 500))
        if len(train) < 25:
            raise ValueError("Insufficient training sites in " + tile)
        predictions = {}
        for model in MODELS:
            x = design(model, predictors, train)
            beta, _, rank, _ = np.linalg.lstsq(x[train], y[train], rcond=None)
            if rank != x.shape[1]:
                raise ValueError(f"Rank deficiency in {tile}/{model}")
            predictions[model] = x[test] @ beta
        for j, i in enumerate(test):
            site = eligible[i]
            record = {
                "site": site["site"],
                "tile": tile,
                "n_species": site["n"],
                "n_train": len(train),
                "nearest_train_km": float(distances[i, train].min()),
                "observed": float(y[i]),
            }
            record.update({model: float(predictions[model][j]) for model in MODELS})
            results.append(record)
    return results


def evaluate(rows):
    y = np.array([r["observed"] for r in rows])
    tiles = np.array([r["tile"] for r in rows])
    keys, groups = np.unique(tiles, return_inverse=True)
    counts = np.bincount(groups)
    rng = np.random.default_rng(10079)
    draws = rng.integers(0, len(keys), size=(5000, len(keys)))
    scores = {}
    bootstrap = {}
    for model in MODELS:
        error = np.array([r[model] for r in rows]) - y
        ss = np.bincount(groups, weights=error**2)
        rmse = float(np.sqrt(np.mean(error**2)))
        scores[model] = {
            "rmse_log10": rmse,
            "mae_log10": float(np.mean(np.abs(error))),
            "multiplicative_rmse": 10**rmse,
            "equal_tile_rmse": float(np.sqrt(np.mean(ss / counts))),
        }
        bootstrap[model] = np.sqrt(ss[draws].sum(axis=1) / counts[draws].sum(axis=1))
    diff = bootstrap["latitude"] - bootstrap["cold_moisture"]
    return {
        "sites": len(y),
        "tiles": len(keys),
        "min_train": min(r["n_train"] for r in rows),
        "max_train": max(r["n_train"] for r in rows),
        "min_train_distance_km": min(r["nearest_train_km"] for r in rows),
        "scores": scores,
        "latitude_minus_cold_moisture_rmse": scores["latitude"]["rmse_log10"]
        - scores["cold_moisture"]["rmse_log10"],
        "paired_spatial_bootstrap_95": np.quantile(diff, [0.025, 0.975]).tolist(),
    }


def expected_log_max(log_area, m):
    n = len(log_area)
    den = comb(n, m)
    weights = np.array([comb(i, m - 1) / den for i in range(m - 1, n)])
    if not np.isclose(weights.sum(), 1):
        raise ValueError("Order probabilities do not sum to one")
    return float(weights @ log_area[m - 1 :])


def main(cache, out):
    out.mkdir(parents=True, exist_ok=True)
    rows = read_sources(cache)
    all_sites, conflicts, duplicates = sites_from_rows(rows)
    summaries = {
        "inputs": {
            "rows": len(rows),
            "site_ids": len({r["Site number"] for r in rows}),
            "distinct_species_labels": len({r["Genus species"] for r in rows}),
            "missing_leaf_areas": sum(not r["Leaf size (cm2)"] for r in rows),
            "matched_common_cells": len(rows) * len(COMMON),
            "conflicting_site_fields": conflicts,
            "within_site_duplicate_positive_rows_coalesced_at_unambiguous_sites": duplicates,
        }
    }
    scenarios = (
        ("primary", 10, 0.90, {}),
        ("species20", 20, 0.90, {}),
        ("median", 10, 0.50, {}),
        ("percentile95", 10, 0.95, {}),
        ("simple_leaves", 10, 0.90, {"simple": True}),
        ("single_site_species", 10, 0.90, {"unique_species": True}),
        ("coordinate_split", 10, 0.90, {"separate_coordinates": True}),
    )
    predictions = []
    for name, n, q, options in scenarios:
        sites = sites_from_rows(rows, **options)[0] if options else all_sites
        result = spatial_forecast(sites, n, q)
        summaries[name] = evaluate(result)
        predictions.extend([{"scenario": name, **r} for r in result])
    comparison = []
    for s in all_sites:
        if s["n"] >= 40:
            a, b = [expected_log_max(s["log_area"], m) for m in (10, 40)]
            comparison.append(
                {
                    "site": s["site"],
                    "tile": s["tile"],
                    "n_species": s["n"],
                    "expected_log_max_10": a,
                    "expected_log_max_40": b,
                    "difference": b - a,
                    "factor": 10 ** (b - a),
                }
            )
    diff = np.array([r["difference"] for r in comparison])
    summaries["maxima_sampling"] = {
        "sites": len(diff),
        "geometric_mean_factor_40_vs_10": float(10 ** diff.mean()),
        "factor_quantiles_10_50_90": np.quantile(
            [r["factor"] for r in comparison], [0.1, 0.5, 0.9]
        ).tolist(),
    }
    write_table(out / "forecasts.csv", predictions)
    write_table(out / "rarefaction.csv", comparison)
    (out / "results.json").write_text(
        json.dumps(summaries, indent=2, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache, args.out)
