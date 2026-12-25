#!/usr/bin/env python3
"""Check selected monthly values by direct one-dimensional convolution."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

import numpy as np

from analyze import BASINS, HALF_WIDTH, Store, lowpass_weights


def direct_diagnostics(dates, v, lat, lon, basin):
    lower, upper = BASINS[basin]
    cells = v[:, 0][:, (lon >= lower) & (lon < upper)].astype(np.float64)
    nx, ny = cells.shape[1:]
    flat = cells.reshape(len(dates), nx * ny)
    long_filter = lowpass_weights(8)
    short_filter = lowpass_weights(2)
    lower_freq = np.stack([np.convolve(series, long_filter, mode="same")
                           for series in flat.T], axis=1)
    below_high = np.stack([np.convolve(series, short_filter, mode="same")
                           for series in flat.T], axis=1)
    band = below_high - lower_freq
    upper_freq = flat - below_high

    months = dates.astype("datetime64[M]").astype(int) % 12 + 1
    latitude_weights = np.cos(np.deg2rad(lat))
    latitude_weights /= latitude_weights.sum()
    area_weights = np.tile(latitude_weights / nx, nx)
    checks = {}
    for month in (11, 1, 2, 3):
        i = np.flatnonzero(months == month)
        assert i[0] >= HALF_WIDTH
        band_squared = (band[i] ** 2).mean(axis=0)
        squares = {}
        for name, signal in [("", flat), ("_bp", band), ("_low", lower_freq),
                             ("_high", upper_freq)]:
            centered_differences = signal[i + 2] - signal[i - 2]
            squares["v_diff24" + name + "_area"] = float(
                np.dot((centered_differences ** 2).mean(axis=0), area_weights) / 2)
        squares["v_diff24_cross_area"] = (
            squares["v_diff24_area"] - sum(squares[f"v_diff24_{c}_area"]
                                          for c in ("bp", "low", "high")))
        checks[str(month)] = {
            "v_band_area": float(np.dot(band_squared, area_weights)),
            "v_band_peak": float(band_squared.reshape(nx, ny).mean(axis=0).max()),
            **squares,
        }
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    results = json.loads(args.results.read_text())
    cases = [("coarse", 2001, "north_atlantic"), ("fine", 2001, "north_atlantic"),
             ("coarse", 2016, "central_pacific")]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for grid, year, basin in cases:
            store = Store(grid, args.cache, pool)
            dates, _, v = store.winter(year)
            expected = results[grid]["winters"][str(year)]
            diagnostics = direct_diagnostics(dates, v, store.lat[store.lat_indexes],
                                             store.lon, basin)
            largest_difference = 0
            for month, comparisons in diagnostics.items():
                for name, value in comparisons.items():
                    recorded = expected[month][basin + "_250"][name]
                    difference = abs(value - recorded)
                    assert difference < 1e-9, (grid, year, basin, month, name, difference)
                    largest_difference = max(largest_difference, difference)
            for name, digest in store.hashes.items():
                assert results[grid]["sha256"][name] == digest, (grid, name)
            print(grid, year, basin, "28 direct checks, maximum difference",
                  f"{largest_difference:.3g}")


if __name__ == "__main__":
    main()
