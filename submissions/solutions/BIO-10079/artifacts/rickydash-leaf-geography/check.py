"""Independently reconstruct site forecasts and sample-maximum expectations from the CSV."""

import argparse
from itertools import combinations
import json
from math import comb, floor
from pathlib import Path

import numpy as np
import pandas as pd
from scipy.linalg import lstsq


MODELS = ("constant", "latitude", "annual_climate", "cold_moisture")
COLS = ["Latitude", "Longitude", "MAT", "MAP", "TCM", "MIann"]


def direct_quantile(z, q):
    ordered = sorted(z)
    pos = (len(z) - 1) * q
    lo = int(pos)
    return ordered[lo] + (pos - lo) * (ordered[min(lo + 1, len(z) - 1)] - ordered[lo])


def independent_sites(input_data, scenario):
    data = input_data.copy()
    data["key"] = data["Site number"]
    if scenario == "coordinate_split":
        data["key"] += "@" + data["Latitude"] + "," + data["Longitude"]
    conflicts = data.groupby("key")[COLS].nunique().gt(1).any(axis=1)
    data["species"] = data["Genus species"].str.strip().str.casefold()
    data["area"] = pd.to_numeric(data["Leaf size (cm2)"], errors="coerce")
    data = data[data.area.gt(0)]
    if scenario == "simple_leaves":
        data = data[data["Compound_Simple"] == "S"]
    if scenario == "single_site_species":
        data = data[data.groupby("species").key.transform("nunique") == 1]
    data = data[~data.key.isin(conflicts[conflicts].index)]
    traits = (
        data.groupby(["key", "species"])
        .area.median()
        .map(np.log10)
        .groupby(level=0)
        .agg(list)
    )
    metadata = data.groupby("key")[COLS].first().astype(float)
    metadata["areas"] = traits
    return metadata


def cdf_max_expectation(sorted_area, m):
    n = len(sorted_area)
    return sorted_area[0] + sum(
        increment * (1 - comb(k, m) / comb(n, m))
        for k, increment in enumerate(np.diff(sorted_area), start=1)
    )


def main(source, results):
    obs = pd.read_csv(source, encoding="cp1252", dtype=str, keep_default_na=False)
    saved = pd.read_csv(results / "forecasts.csv", dtype={"site": str})
    summary = json.loads((results / "results.json").read_text())
    fit_count = prediction_count = 0
    worst = 0.0
    for scenario, block in saved.groupby("scenario", sort=False):
        ref = independent_sites(obs, scenario)
        min_taxa = 20 if scenario == "species20" else 10
        ref = ref[ref.areas.str.len() >= min_taxa]
        assert set(ref.index) == set(block.site) and len(ref) == len(block)
        ref = ref.loc[block.site]
        lat, lon = np.radians(ref.Latitude), np.radians(ref.Longitude)
        xyz = np.column_stack(
            [np.cos(lat) * np.cos(lon), np.cos(lat) * np.sin(lon), np.sin(lat)]
        )
        # Arc length on a sphere from a 3D unit-vector dot product.
        dist = 6371.0088 * np.arccos(np.clip(xyz @ xyz.T, -1, 1))
        groups = np.array(
            [
                f"{floor((la + 90) / 20)}:{floor((lo + 180) % 360 / 30)}"
                for la, lo in zip(ref.Latitude, ref.Longitude)
            ]
        )
        np.testing.assert_array_equal(groups, block.tile)
        q = {"median": 0.5, "percentile95": 0.95}.get(scenario, 0.90)
        y = np.array([direct_quantile(v, q) for v in ref.areas])
        np.testing.assert_allclose(y, block.observed, rtol=0, atol=3e-12)
        np.testing.assert_array_equal([len(v) for v in ref.areas], block.n_species)
        t = np.array(ref.MAT)
        r = np.log10(ref.MAP.to_numpy())
        c = np.array(ref.TCM)
        m = np.log10(ref.MIann.to_numpy())
        lat_abs = abs(ref.Latitude.to_numpy())
        one = np.ones(len(ref))
        designs = [
            one[:, None],
            np.column_stack([one, lat_abs, lat_abs**2]),
            np.column_stack([one, t, r, t * r]),
            np.column_stack([one, c, m, c * m]),
        ]
        for tile in sorted(set(groups)):
            test = groups == tile
            train = (~test) & (np.min(dist[:, test], axis=1) > 500)
            np.testing.assert_array_equal(
                block.loc[test, "n_train"], np.full(test.sum(), train.sum())
            )
            nearest = dist[np.ix_(test, train)].min(axis=1)
            np.testing.assert_allclose(
                nearest, block.loc[test, "nearest_train_km"], rtol=0, atol=1e-6
            )
            for model, x in zip(MODELS, designs):
                # Uncentered polynomial basis and rank-revealing QR differ from the main SVD fit.
                estimate = lstsq(x[train], y[train], lapack_driver="gelsy")[0]
                err = np.max(
                    abs(x[test] @ estimate - block.loc[test, model].to_numpy())
                )
                if err > 5e-11:
                    raise ValueError(f"{scenario}/{tile}/{model}: {err}")
                worst = max(worst, float(err))
                fit_count += 1
                prediction_count += int(test.sum())
        for model in MODELS:
            rmse = float(np.linalg.norm(block[model].to_numpy() - y) / np.sqrt(len(y)))
            assert abs(rmse - summary[scenario]["scores"][model]["rmse_log10"]) < 1e-12
    primary = saved[saved.scenario == "primary"].copy()
    primary["lat_sq"] = (primary.latitude - primary.observed) ** 2
    primary["clim_sq"] = (primary.cold_moisture - primary.observed) ** 2
    g = primary.groupby("tile", sort=True)
    totals = g[["lat_sq", "clim_sq"]].sum().to_numpy()
    sizes = g.size().to_numpy()
    generator = np.random.default_rng(10079)
    intervals = []
    for _ in range(5000):
        w = np.bincount(
            generator.choice(len(sizes), size=len(sizes)), minlength=len(sizes)
        )
        rmse = np.sqrt((w @ totals) / (w @ sizes))
        intervals.append(rmse[0] - rmse[1])
    np.testing.assert_allclose(
        np.quantile(intervals, [0.025, 0.975]),
        summary["primary"]["paired_spatial_bootstrap_95"],
        atol=1e-12,
    )
    ref = independent_sites(obs, "primary")
    rare = pd.read_csv(results / "rarefaction.csv", dtype={"site": str})
    assert set(rare.site) == set(ref[ref.areas.str.len() >= 40].index)
    for row in rare.itertuples():
        z = sorted(ref.loc[row.site, "areas"])
        for m, v in ((10, row.expected_log_max_10), (40, row.expected_log_max_40)):
            np.testing.assert_allclose(cdf_max_expectation(z, m), v, rtol=0, atol=1e-13)
    # A finite exact enumeration also covers ties and negative logs.
    example = [-2.0, -1.0, -1.0, 0.0, 2.0, 4.0, 6.0]
    for m in range(1, len(example) + 1):
        exact = np.mean([max(x) for x in combinations(example, m)])
        np.testing.assert_allclose(cdf_max_expectation(example, m), exact, atol=1e-14)
    receipt = {
        "site_scenario_rows": len(saved),
        "individual_predictions": prediction_count,
        "separate_QR_fits": fit_count,
        "max_abs_difference_log10": worst,
        "rarefied_expectations_checked": 2 * len(rare),
        "independent_bootstrap_draws": 5000,
        "enumerated_subset_draws": 2 ** len(example) - 1,
        "passed": True,
    }
    (results / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("results", type=Path)
    a = p.parse_args()
    main(a.source, a.results)
