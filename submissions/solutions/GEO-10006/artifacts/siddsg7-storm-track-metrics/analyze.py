#!/usr/bin/env python3
"""Retrieve ERA5 WeatherBench 2 chunks and compare storm-track measurements."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import time
from urllib.request import urlopen

from numcodecs import get_codec
import numpy as np
from scipy.signal import fftconvolve


ROOT = "https://storage.googleapis.com/weatherbench2/datasets/era5/"
RESOLUTIONS = {"coarse": "64x32", "fine": "128x64"}
WINTERS = {"coarse": range(2000, 2021), "fine": range(2001, 2021, 4)}
BASINS = {
    "central_pacific": (160, 200),
    "north_atlantic": (290, 330),
    "western_pacific": (140, 180),
    "eastern_pacific": (180, 220),
}
LEVELS = (250, 850)
VARIABLES = ("u_component_of_wind", "v_component_of_wind")
ANALYSIS_MONTHS = (11, 1, 2, 3)
REF_TIME = np.datetime64("1959-01-01T00")
HALF_WIDTH = 64  # 16 days at six-hour cadence.


class Store:
    """Small reader for these source Zarr v2 layouts."""

    def __init__(self, resolution, cache, executor):
        name = RESOLUTIONS[resolution]
        self.base = ROOT + f"1959-2022-6h-{name}_equiangular_conservative.zarr/"
        self.cache = cache / name
        self.pool = executor
        self.hashes = {}
        self.metadata = json.loads(self.get(".zmetadata"))["metadata"]
        self.lon = self.coordinate("longitude")
        self.lat = self.coordinate("latitude")
        levels = self.coordinate("level")
        self.level_indexes = [np.flatnonzero(levels == wanted).item() for wanted in LEVELS]
        self.lat_indexes = np.flatnonzero((self.lat >= 25) & (self.lat < 65))
        hours = self.coordinate("time")
        if not np.array_equal(hours, 6 * np.arange(hours.size)):
            raise ValueError("Unexpected source time coordinate")
        self.time_count = hours.size

    def get(self, key):
        path = self.cache / key
        if path.is_file():
            content = path.read_bytes()
        else:
            for attempt in range(3):
                try:
                    with urlopen(self.base + key, timeout=45) as response:
                        content = response.read()
                    break
                except OSError:
                    if attempt == 2:
                        raise
                    time.sleep(2**attempt)
            path.parent.mkdir(parents=True, exist_ok=True)
            temporary = path.with_name(path.name + ".partial")
            temporary.write_bytes(content)
            temporary.replace(path)
        self.hashes[key] = sha256(content).hexdigest()
        return content

    def decoded(self, name, key):
        config = self.metadata[name + "/.zarray"]
        codec = get_codec(config["compressor"])
        return np.frombuffer(codec.decode(self.get(name + "/" + key)), dtype=config["dtype"])

    def coordinate(self, name):
        config = self.metadata[name + "/.zarray"]
        count = (config["shape"][0] + config["chunks"][0] - 1) // config["chunks"][0]
        values = [self.decoded(name, str(i)) for i in range(count)]
        return np.concatenate(values)[:config["shape"][0]]

    def read_chunk(self, job):
        name, index = job
        config = self.metadata[name + "/.zarray"]
        if self.metadata[name + "/.zattrs"]["_ARRAY_DIMENSIONS"] != [
            "time", "level", "longitude", "latitude"
        ]:
            raise ValueError("Unexpected variable dimension order")
        values = self.decoded(name, f"{index}.0.0.0").reshape(config["chunks"])
        valid = min(len(values), self.time_count - index * len(values))
        values = values[:valid]
        values = np.take(values[:, self.level_indexes], self.lat_indexes, axis=3)
        if not np.isfinite(values).all():
            raise ValueError(f"Nonfinite selected data in {name} chunk {index}")
        return values

    def winter(self, year):
        dates = np.arange(np.datetime64(f"{year}-10-15T00"),
                          np.datetime64(f"{year + 1}-04-17T00"), np.timedelta64(6, "h"))
        start = int((dates[0] - REF_TIME) / np.timedelta64(6, "h"))
        end = start + len(dates)
        if not 0 <= start < end <= self.time_count:
            raise ValueError(f"Winter {year} has an incomplete archive window")
        chunks = self.metadata[VARIABLES[0] + "/.zarray"]["chunks"][0]
        if chunks != self.metadata[VARIABLES[1] + "/.zarray"]["chunks"][0]:
            raise ValueError("Wind variables use different time chunk sizes")
        begin_chunk, offset = divmod(start, chunks)
        end_chunk = (end + chunks - 1) // chunks
        jobs = [(name, i) for name in VARIABLES for i in range(begin_chunk, end_chunk)]
        blocks = list(self.pool.map(self.read_chunk, jobs))
        count = end_chunk - begin_chunk
        first = np.concatenate(blocks[:count])[offset:offset + len(dates)]
        second = np.concatenate(blocks[count:])[offset:offset + len(dates)]
        return dates, first, second


def lowpass_weights(period):
    lag = np.arange(-HALF_WIDTH, HALF_WIDTH + 1)
    window = np.sinc(lag / (HALF_WIDTH + 1))
    cutoff = 1 / (4 * period)
    weights = 2 * cutoff * np.sinc(2 * cutoff * lag) * window
    return weights / weights.sum()


def metrics(dates, u, v, lat, lon):
    low_weights = lowpass_weights(8)
    weights = lowpass_weights(2) - low_weights
    if abs(weights.sum()) > 1e-12:
        raise ValueError("Bandpass must remove a constant")
    shaped_weights = weights[:, None, None, None]
    synoptic_u = fftconvolve(u.astype(np.float64), shaped_weights, mode="same", axes=0)
    synoptic_v = fftconvolve(v.astype(np.float64), shaped_weights, mode="same", axes=0)
    low_v = fftconvolve(v.astype(np.float64), low_weights[:, None, None, None],
                        mode="same", axes=0)
    month_number = dates.astype("datetime64[M]").astype(np.int64) % 12 + 1
    area_weights = np.cos(np.deg2rad(lat))
    result = {}
    for month in ANALYSIS_MONTHS:
        indexes = np.flatnonzero(month_number == month)
        if indexes[0] < HALF_WIDTH or indexes[-1] >= len(dates) - HALF_WIDTH:
            raise ValueError("Monthly interval touches the bandpass boundary")
        monthly_v = (synoptic_v[indexes] ** 2).mean(axis=0)
        monthly_u = (synoptic_u[indexes] ** 2).mean(axis=0)
        delta_v = v[indexes + 2].astype(np.float64) - v[indexes - 2]
        delta_bp = synoptic_v[indexes + 2] - synoptic_v[indexes - 2]
        delta_low = low_v[indexes + 2] - low_v[indexes - 2]
        delta_high = delta_v - delta_bp - delta_low
        diagnostics = {
            "v_band": monthly_v,
            "eke_band": (monthly_u + monthly_v) / 2,
            "v_diff24": (delta_v**2).mean(axis=0) / 2,
            "mean_u": u[indexes].mean(axis=0, dtype=np.float64),
        }
        component_diagnostics = {
            "v_diff24_bp": (delta_bp**2).mean(axis=0) / 2,
            "v_diff24_low": (delta_low**2).mean(axis=0) / 2,
            "v_diff24_high": (delta_high**2).mean(axis=0) / 2,
            "v_diff24_cross": (delta_low * delta_bp + delta_bp * delta_high
                               + delta_low * delta_high).mean(axis=0),
        }
        np.testing.assert_allclose(sum(component_diagnostics.values()),
                                   diagnostics["v_diff24"], rtol=2e-12, atol=2e-12)
        result[str(month)] = {}
        for basin, (left, right) in BASINS.items():
            inside = (lon >= left) & (lon < right)
            for index, level in enumerate(LEVELS):
                values = {}
                for name, field in diagnostics.items():
                    zonal = field[index, inside, :].mean(axis=0)
                    peak = int(np.argmax(zonal))
                    values[name + "_area"] = float(np.average(zonal, weights=area_weights))
                    values[name + "_peak"] = float(zonal[peak])
                    values[name + "_latitude"] = float(lat[peak])
                for name, field in component_diagnostics.items():
                    zonal = field[index, inside, :].mean(axis=0)
                    values[name + "_area"] = float(np.average(zonal, weights=area_weights))
                result[str(month)][f"{basin}_{level}"] = values
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--only", choices=RESOLUTIONS)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    results = {}
    choices = [args.only] if args.only else RESOLUTIONS
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for resolution in choices:
            store = Store(resolution, args.cache, pool)
            seasons = {}
            for year in WINTERS[resolution]:
                dates, u, v = store.winter(year)
                seasons[str(year)] = metrics(dates, u, v, store.lat[store.lat_indexes], store.lon)
                print(f"{resolution} winter {year}–{year + 1}", flush=True)
            results[resolution] = {"base": store.base, "sha256": store.hashes, "winters": seasons}
    args.output.write_text(json.dumps(results, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
