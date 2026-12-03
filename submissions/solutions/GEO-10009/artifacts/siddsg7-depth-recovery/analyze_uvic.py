"""Compute volume-weighted pH and saturation diagnostics from selected UVic output."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

import gsw
import numpy as np
import PyCO2SYS as co2
from scipy.io import netcdf_file

from fetch_uvic import ANNUAL, FIELDS, FIXED, Header, PLAN, header_and_ranges


BANDS = {
    "0–100 m": (0, 100),
    "100–1000 m": (100, 1000),
    "1000–3000 m": (1000, 3000),
    "3000–6080 m": (3000, 6080),
}
SOLVERS = {"primary": (10, 0), "sensitivity": (14, 50)}
SOURCE_HASHES = (
    "ca449dd29f04859f5002a62dc66d8c251216b5ab02e053140a273a01e3ecd03b",
    "90f004224f235a90c48dc75e9f8f7e2280c29f8abcb42c49dbab479fe8aa8070",
    "12f1603010c1f638233db2f5a85c52f1c36b9403d6d6a7ea25931a50325e4821",
    "c196a472e28da2488542404a5e2f1cee085cfb3ef09c7814d0809f26a7246c70",
)


def unpack(part, metadata, record_offset=0):
    _, shape, _, _, itemsize, dtype, begin, size = metadata
    data, origin = part
    values = np.frombuffer(data, dtype, count=size // itemsize, offset=begin + record_offset - origin)
    return values.reshape(tuple(length for length in shape if length is not None))


def part(job):
    cache, name, begin, length = job
    data = (cache / f"{name}.{begin}-{begin + length - 1}.part").read_bytes()
    assert len(data) == length
    return data, begin


def grid_snapshot(cache, name):
    steps = PLAN[name]
    jobs = iter(header_and_ranges(cache, name, steps))
    with Header(cache / f"{name}.0-65535.part", "r", mmap=False) as nc:
        layout = nc.header
        assert all(layout[k][0] == ("time", "depth", "latitude", "longitude") for k in FIELDS[:5])
        assert layout["O_phsur"][0] == ("time", "latitude", "longitude")
        assert layout["time"][2]["units"] == b"years since 0-1-1"
        assert layout["O_dic"][2]["units"] == layout["O_alk"][2]["units"] == b"mol m-3"
        assert layout["O_po4"][2]["units"] == b"mol m-3"
        record_size = sum(item[-1] for item in layout.values() if item[1] and item[1][0] is None)
    static = part(next(jobs))
    grid = {field: unpack(static, layout[field]) for field in FIXED}
    for index in steps:
        time, surface, columns = (part(next(jobs)) for _ in range(3))
        offset = record_size * index
        year = unpack(time, layout["time"], offset).item()
        values = {field: unpack(columns, layout[field], offset) for field in FIELDS[:5]}
        values["O_phsur"] = unpack(surface, layout["O_phsur"], offset)
        yield year, grid, values


def weighted(x, weights):
    return float(np.sum(x * weights, dtype=np.float64) / weights.sum(dtype=np.float64))


def calculate(grid, values, variant):
    wet = np.arange(19)[:, None, None] < grid["G_kmt"]
    assert all(np.array_equal(values[field] < 1e20, wet) for field in FIELDS[:5])
    assert np.all(values["O_phsur"][~wet[0]] > 1e20)
    sal, theta, dic, ta, po4 = [values[k][wet].astype(np.float64) for k in (
        "O_sal", "O_temp", "O_dic", "O_alk", "O_po4"
    )]
    lat = np.broadcast_to(grid["G_latT"], wet.shape)[wet]
    depth = np.broadcast_to(grid["depth"][:, None, None], wet.shape)[wet]
    pressure = gsw.p_from_z(-depth, lat)
    reference_salinity = gsw.SR_from_SP(sal)
    ct = gsw.CT_from_pt(reference_salinity, theta)
    temperature = gsw.t_from_CT(reference_salinity, ct, pressure)
    to_umol_kg = 1e6 / gsw.rho(reference_salinity, ct, pressure)
    constants, silicate = SOLVERS[variant]
    result = co2.sys(
        par1=ta * to_umol_kg, par2=dic * to_umol_kg, par1_type=1, par2_type=2,
        salinity=sal, temperature=temperature, pressure=pressure,
        total_phosphate=po4 * to_umol_kg, total_silicate=silicate,
        opt_k_carbonic=constants, opt_pH_scale=1,
    )
    ph, omega = result["pH_total"], result["saturation_aragonite"]
    assert np.all(np.isfinite(ph)) and np.all((ph > 6) & (ph < 10))
    assert np.all(np.isfinite(omega)) and np.all(omega >= 0)
    return wet, ph, omega


def band_volumes(grid, wet):
    area = np.broadcast_to(grid["G_areaT"], wet.shape)[wet]
    edges = grid["depth_edges"]
    assert np.array_equal(np.diff(edges), grid["G_dzt"])
    for label, (start, stop) in BANDS.items():
        overlap = np.maximum(0, np.minimum(edges[1:], stop) - np.maximum(edges[:-1], start))
        thickness = np.broadcast_to(overlap[:, None, None], wet.shape)[wet]
        yield label, area * thickness


def summary(grid, values, states):
    wet, ph, omega = states
    surface_raw = values["O_phsur"][wet[0]]
    surface_valid = surface_raw < 1e20
    assert surface_valid.sum() == 6344
    top_area = grid["G_areaT"][wet[0]][surface_valid]
    regions = {}
    for label, vol in band_volumes(grid, wet):
        regions[label] = {
            "mean_pH_total": weighted(ph, vol),
            "mean_Hplus_nmol_per_kg": weighted(1e9 * 10**(-ph), vol),
            "mean_Omega_arag": weighted(omega, vol),
            "fraction_Omega_arag_below_1": weighted(omega < 1, vol),
            "volume_m3": float(vol.sum()),
        }
    top_count = wet[0].sum()
    return {
        "depth_bands": regions,
        "model_surface_pH": weighted(surface_raw[surface_valid], top_area),
        "calculated_top_layer_pH_total": weighted(ph[:top_count][surface_valid], top_area),
    }


def paired_bands(grid, reference, overshoot):
    wet, reference_ph, reference_omega = reference
    assert np.array_equal(wet, overshoot[0])
    _, overshoot_ph, overshoot_omega = overshoot
    regions = {}
    for label, volume in band_volumes(grid, wet):
        ph_delta = overshoot_ph - reference_ph
        reference_under = reference_omega < 1
        overshoot_under = overshoot_omega < 1
        regions[label] = {
            "pH_lower_by_over_0.02_fraction": weighted(ph_delta < -0.02, volume),
            "pH_higher_by_over_0.02_fraction": weighted(ph_delta > 0.02, volume),
            "Omega_newly_below_1_fraction": weighted(overshoot_under & ~reference_under, volume),
            "Omega_newly_at_least_1_fraction": weighted(reference_under & ~overshoot_under, volume),
        }
    return regions


def annual_series(cache, names):
    years, co2s, surface_ph, emissions = [], [], [], []
    for name in names:
        file = cache / name
        assert sha256(file.read_bytes()).hexdigest() == SOURCE_HASHES[ANNUAL.index(name)]
        with netcdf_file(file, "r", mmap=False) as nc:
            for key, series in zip(("time", "A_co2", "O_phsur", "F_co2emit"),
                                   (years, co2s, surface_ph, emissions)):
                series.extend(nc.variables[key][:].astype(np.float64))
    years = np.asarray(years)
    assert np.all(np.diff(years) == 1)
    return years, np.asarray(co2s), np.asarray(surface_ph), np.asarray(emissions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    args = parser.parse_args()
    variants = {mode: {"reference": {}, "overshoot": {}, "paired": {}} for mode in SOLVERS}
    reference_fields = {}
    common_grid = None
    for name in PLAN:
        pathway = "reference" if "rcp26" in name else "overshoot"
        for year, grid, values in grid_snapshot(args.cache, name):
            print(f"Calculating {name} at model year {year:.0f}", file=sys.stderr, flush=True)
            if common_grid is None:
                common_grid = grid
            assert all(np.array_equal(grid[v], common_grid[v]) for v in FIXED)
            for mode in variants:
                if mode == "sensitivity" and year not in (1755, 2301, 2501, 3001):
                    continue
                states = calculate(grid, values, mode)
                values_out = summary(grid, values, states)
                if name == "tavg.hist.nc":
                    variants[mode]["baseline"] = values_out
                    continue
                variants[mode][pathway][int(year)] = values_out
                key = (mode, int(year))
                if pathway == "reference":
                    reference_fields[key] = states
                else:
                    variants[mode]["paired"][int(year)] = paired_bands(
                        grid, reference_fields.pop(key), states
                    )

    assert not reference_fields
    atm = {}
    for pathway, names in (("reference", (ANNUAL[0], ANNUAL[2])),
                           ("overshoot", (ANNUAL[1], ANNUAL[3]))):
        years, ppm, ph, emission = annual_series(args.cache, names)
        atm[pathway] = {}
        for year in sorted(variants["primary"][pathway]):
            window = (year - 5 < years) & (years < year + 5)
            assert window.sum() == 10
            assert abs(ph[window].mean() - variants["primary"][pathway][year]["model_surface_pH"]) < 1e-4
            atm[pathway][year] = {
                "A_co2_ppm": float(ppm[window].mean()),
                "model_surface_pH_annual_statistic": float(ph[window].mean()),
                "CO2_emissions_Pg_per_year": float(emission[window].mean()),
            }
    print(json.dumps({"annual_statistics_10_year_windows": atm, "chemistry": variants},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
