#!/usr/bin/env python3
"""Bounded phantom spectral-shift calibration; no human or clinical inference."""

from __future__ import annotations
import argparse, csv, hashlib, itertools, json, math, platform, time
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import least_squares, minimize_scalar

AMPLITUDES = np.array([0.087, 0.694, 0.128, 0.004, 0.039, 0.048])
BASE_PPM = np.array([-3.8, -3.4, -2.6, -1.94, -0.39, 0.60])
GAMMA_HZ_PER_T_PPM = 42.57747892
CALIBRATION_FRACTIONS = (0.053, 0.413)
FRACTION_BOUNDS = (0.0, 0.60)
R2STAR_BOUNDS = (0.0, 300.0)  # s^-1
SHIFT_BOUNDS = (-0.20, 0.30)  # ppm
METHODS = ("standard_3p4ppm", "fixed_room_3p5ppm", "calibrated")


def fat_spectrum(row, delta_ppm):
    t = np.asarray(row["te_seconds"], dtype=float)
    frequencies_hz = GAMMA_HZ_PER_T_PPM * row["field_tesla"] * (BASE_PPM - delta_ppm)
    return np.exp(2j * np.pi * t[:, None] * frequencies_hz) @ AMPLITUDES


def observed(row, variant="primary", statistic="mean_magnitude"):
    y = np.asarray(row["variants"][variant][statistic], dtype=float)
    return y / y.max()


def design(t, c, f, r2star):
    return np.abs((1.0 - f) + f * c) * np.exp(-r2star * t)


def amplitude_profile(y, u):
    amplitude = max(0.0, float(y @ u / (u @ u)))
    return amplitude, amplitude * u - y


def fixed_fraction_loss(row, delta, variant="primary", statistic="mean_magnitude"):
    y = observed(row, variant, statistic)
    t = np.asarray(row["te_seconds"])
    c = fat_spectrum(row, delta)
    f = row["nominal_fraction"]

    def cost(r):
        return float(np.sum(amplitude_profile(y, design(t, c, f, r))[1] ** 2))

    sol = minimize_scalar(
        cost, bounds=R2STAR_BOUNDS, method="bounded", options={"xatol": 1e-9}
    )
    candidates = [
        (float(sol.fun), float(sol.x)),
        (cost(0.0), 0.0),
        (cost(300.0), 300.0),
    ]
    return min(candidates)


def calibration_rows(rows):
    return [
        r
        for r in rows
        if r["site"] == 1
        and r["visit"] == "begin"
        and r["nominal_fraction"] in CALIBRATION_FRACTIONS
    ]


def calibrate(rows, variant="primary", statistic="mean_magnitude"):
    training = calibration_rows(rows)
    assert len(training) == 8

    def objective(delta):
        return sum(
            fixed_fraction_loss(r, delta, variant, statistic)[0] for r in training
        )

    grid = np.linspace(*SHIFT_BOUNDS, 101)
    values = np.array([objective(d) for d in grid])
    candidates = [
        (float(values[0]), float(grid[0])),
        (float(values[-1]), float(grid[-1])),
    ]
    # Refine every sampled local minimum, rather than assuming one shift basin.
    for i in range(1, len(grid) - 1):
        if values[i] <= values[i - 1] and values[i] <= values[i + 1]:
            sol = minimize_scalar(
                objective,
                bounds=(grid[i - 1], grid[i + 1]),
                method="bounded",
                options={"xatol": 1e-11},
            )
            candidates.append((float(sol.fun), float(sol.x)))
    value, delta = min(candidates)
    return {
        "delta_ppm": delta,
        "normalized_signal_sse": value,
        "training_roi_keys": [r["roi_key"] for r in training],
        "profile_delta_ppm": grid.tolist(),
        "profile_sse": values.tolist(),
        "standard_sse": objective(0.0),
        "fixed_room_sse": objective(0.10),
    }


def estimate(row, delta, variant="primary", statistic="mean_magnitude"):
    y = observed(row, variant, statistic)
    t = np.asarray(row["te_seconds"])
    c = fat_spectrum(row, delta)

    def residual(theta):
        f, r = theta
        return amplitude_profile(y, design(t, c, f, r))[1]

    # Search both magnitude basins; near-balanced mixtures may have a second minimum.
    ff, rr = np.meshgrid(
        np.linspace(*FRACTION_BOUNDS, 121),
        np.linspace(*R2STAR_BOUNDS, 61),
        indexing="ij",
    )
    ff = ff.ravel()
    rr = rr.ravel()
    u = np.abs(1 - ff[:, None] + ff[:, None] * c) * np.exp(-rr[:, None] * t)
    dot = u @ y
    norm = np.sum(u * u, axis=1)
    grid_cost = np.sum(y * y) - dot * dot / norm
    seeds = []
    for index in np.argsort(grid_cost):
        seed = np.array([ff[index], rr[index]])
        if all(
            abs(seed[0] - old[0]) > 0.02 or abs(seed[1] - old[1]) > 20 for old in seeds
        ):
            seeds.append(seed)
        if len(seeds) == 3:
            break
    # Include the original well-separated starts to expose missed local minima.
    seeds.extend([np.array([f, 30.0]) for f in (0.03, 0.30, 0.55)])
    fits = [
        least_squares(
            residual,
            seed,
            bounds=(
                [FRACTION_BOUNDS[0], R2STAR_BOUNDS[0]],
                [FRACTION_BOUNDS[1], R2STAR_BOUNDS[1]],
            ),
            xtol=1e-11,
            ftol=1e-11,
            gtol=1e-11,
            max_nfev=250,
        )
        for seed in seeds
    ]
    fit = min(fits, key=lambda x: float(x.fun @ x.fun))
    amplitude, resid = amplitude_profile(y, design(t, c, *fit.x))
    unique = []
    for solution in sorted(fits, key=lambda x: float(x.fun @ x.fun)):
        if all(abs(solution.x[0] - old["fraction"]) > 1e-4 for old in unique):
            unique.append(
                {
                    "fraction": float(solution.x[0]),
                    "r2star_per_second": float(solution.x[1]),
                    "normalized_signal_sse": float(solution.fun @ solution.fun),
                }
            )
    return {
        "fraction": float(fit.x[0]),
        "r2star_per_second": float(fit.x[1]),
        "relative_amplitude": amplitude,
        "normalized_signal_sse": float(resid @ resid),
        "optimality": float(fit.optimality),
        "success": bool(fit.success),
        "distinct_local_solutions": unique,
    }


def cohort(row):
    if row["nominal_fraction"] == 1.0:
        return "pure_fat_null_only"
    if row["site"] == 1 and row["visit"] == "begin":
        return (
            "calibration"
            if row["nominal_fraction"] in CALIBRATION_FRACTIONS
            else "same_site_initial_secondary"
        )
    if row["nominal_fraction"] in CALIBRATION_FRACTIONS:
        return "calibration_fraction_secondary"
    if row["site"] == 1 and row["visit"] == "end":
        return "temporal_holdout"
    return "external_site_holdout"


def metrics(records, name):
    if name == "released_reconstruction":
        error = np.array(
            [r["published_pdff_pp"] - 100 * r["nominal_fraction"] for r in records]
        )
    else:
        error = np.array(
            [
                100 * (r["estimates"][name]["fraction"] - r["nominal_fraction"])
                for r in records
            ]
        )
    bias = error.mean()
    return {
        "n_roi_curves": len(records),
        "bias_pp": float(bias),
        "mae_pp": float(abs(error).mean()),
        "rmse_pp": float(np.sqrt(np.mean(error**2))),
        "centered_rms_error_pp": float(np.sqrt(np.mean((error - bias) ** 2))),
        "maximum_absolute_error_pp": float(abs(error).max()),
    }


def summarize(records):
    result = {}
    for group in (
        "external_site_holdout",
        "temporal_holdout",
        "same_site_initial_secondary",
        "calibration",
    ):
        subset = [r for r in records if r["cohort"] == group]
        result[group] = {
            m: metrics(subset, m) for m in METHODS + ("released_reconstruction",)
        }
    external = [r for r in records if r["cohort"] == "external_site_holdout"]
    result["external_by_site"] = {
        str(s): {
            m: metrics([r for r in external if r["site"] == s], m) for m in METHODS
        }
        for s in range(2, 7)
    }
    result["external_by_field_tesla"] = {
        str(b): {
            m: metrics([r for r in external if r["nominal_field_tesla"] == b], m)
            for m in METHODS
        }
        for b in (1.5, 3.0)
    }
    result["external_by_nominal_fraction"] = {
        str(f): {
            m: metrics([r for r in external if r["nominal_fraction"] == f], m)
            for m in METHODS
        }
        for f in sorted({r["nominal_fraction"] for r in external})
    }
    return result


def site_uncertainty(records):
    external = [r for r in records if r["cohort"] == "external_site_holdout"]
    site_mse = {
        m: np.array(
            [
                metrics([r for r in external if r["site"] == s], m)["rmse_pp"] ** 2
                for s in range(2, 7)
            ]
        )
        for m in METHODS
    }
    # All 5^5 ordered resamples of the five observed sites, equal weights within site.
    resamples = np.array(list(itertools.product(range(5), repeat=5)))
    results = {}
    for other in ("standard_3p4ppm", "fixed_room_3p5ppm"):
        improvement = np.sqrt(site_mse[other][resamples].mean(axis=1)) - np.sqrt(
            site_mse["calibrated"][resamples].mean(axis=1)
        )
        mse_differences = site_mse[other] - site_mse["calibrated"]
        signs = np.array(list(itertools.product((-1, 1), repeat=5)))
        statistic = abs(mse_differences.mean())
        signflip_p = float(
            np.mean(abs((signs * mse_differences).mean(axis=1)) >= statistic - 1e-12)
        )
        results[other] = {
            "rmse_reduction_pp": float(
                np.sqrt(site_mse[other].mean()) - np.sqrt(site_mse["calibrated"].mean())
            ),
            "empirical_site_bootstrap_percentile95_pp": np.quantile(
                improvement, [0.025, 0.975]
            ).tolist(),
            "ordered_site_resamples": int(len(resamples)),
            "two_sided_site_signflip_p_conditional_exchangeability": signflip_p,
            "sites_improved_mse_of_five": int(np.sum(mse_differences > 0)),
        }
    return results


def pure_vial_null(rows):
    training = [
        r
        for r in rows
        if r["site"] == 1
        and r["visit"] == "begin"
        and r["nominal_fraction"] in (0.0, 1.0)
    ]
    grid = np.linspace(*SHIFT_BOUNDS, 101)
    profile = [sum(fixed_fraction_loss(r, d)[0] for r in training) for d in grid]
    return {
        "n_actual_pure_vial_curves": len(training),
        "minimum_sse": min(profile),
        "maximum_sse": max(profile),
        "range_sse": max(profile) - min(profile),
        "delta_ppm": grid.tolist(),
        "sse": profile,
    }


def run(input_path, output_dir):
    start = time.monotonic()
    output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    payload = json.loads(Path(input_path).read_text())
    rows = payload["rows"]
    analysis_sets = [
        ("primary", "mean_magnitude"),
        ("small", "mean_magnitude"),
        ("large", "mean_magnitude"),
        ("primary", "median_magnitude"),
    ]
    all_results = {}
    csv_records = []
    for variant, statistic in analysis_sets:
        key = variant + "_" + statistic
        calibration = calibrate(rows, variant, statistic)
        deltas = {
            "standard_3p4ppm": 0.0,
            "fixed_room_3p5ppm": 0.10,
            "calibrated": calibration["delta_ppm"],
        }
        records = []
        for row in rows:
            if row["nominal_fraction"] == 1.0:
                continue
            rec = {
                k: row[k]
                for k in (
                    "roi_key",
                    "acquisition",
                    "site",
                    "visit",
                    "field_tesla",
                    "nominal_field_tesla",
                    "protocol",
                    "nominal_fraction",
                )
            }
            rec["cohort"] = cohort(row)
            rec["published_pdff_pp"] = row["variants"][variant][
                "published_pdff_median_pp"
            ]
            rec["estimates"] = {
                name: estimate(row, d, variant, statistic) for name, d in deltas.items()
            }
            records.append(rec)
            if key == "primary_mean_magnitude":
                for method, e in rec["estimates"].items():
                    csv_records.append(
                        {k: v for k, v in rec.items() if k != "estimates"}
                        | {
                            "method": method,
                            "estimated_pdff_pp": 100 * e["fraction"],
                            "error_pp": 100 * (e["fraction"] - row["nominal_fraction"]),
                            "r2star_per_second": e["r2star_per_second"],
                            "normalized_signal_sse": e["normalized_signal_sse"],
                        }
                    )
        all_results[key] = {
            "calibration": calibration,
            "summary": summarize(records),
            "records": records,
        }
        print(
            key,
            "delta ppm",
            calibration["delta_ppm"],
            "external RMSE pp",
            {
                k: round(v["rmse_pp"], 6)
                for k, v in all_results[key]["summary"]["external_site_holdout"].items()
            },
            flush=True,
        )
    primary = all_results["primary_mean_magnitude"]
    result = {
        "problem_id": "HLTH-20362",
        "scope": "Measured oil-water phantom; exploratory conditional vial identity",
        "source_roi_sha256": hashlib.sha256(Path(input_path).read_bytes()).hexdigest(),
        "model": {
            "fat_amplitudes": AMPLITUDES.tolist(),
            "base_fat_water_shifts_ppm": BASE_PPM.tolist(),
            "gamma_hz_per_tesla_ppm": GAMMA_HZ_PER_T_PPM,
            "fraction_bounds": FRACTION_BOUNDS,
            "r2star_per_second_bounds": R2STAR_BOUNDS,
            "delta_ppm_bounds": SHIFT_BOUNDS,
            "calibration_fractions": CALIBRATION_FRACTIONS,
        },
        "results": all_results,
        "site_uncertainty": site_uncertainty(primary["records"]),
        "pure_vial_null": pure_vial_null(rows),
        "environment": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
        },
        "elapsed_seconds": time.monotonic() - start,
    }
    (output_dir / "analysis.json").write_text(json.dumps(result, indent=2) + "\n")
    with (output_dir / "primary_predictions.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(csv_records[0]))
        writer.writeheader()
        writer.writerows(csv_records)
    compact = {
        key: val
        for key, val in result.items()
        if key not in ("results", "pure_vial_null")
    }
    compact["primary_summary"] = primary["summary"]
    compact["sensitivity"] = {
        k: {
            "delta_ppm": v["calibration"]["delta_ppm"],
            "external_site_holdout": v["summary"]["external_site_holdout"],
            "temporal_holdout": v["summary"]["temporal_holdout"],
        }
        for k, v in all_results.items()
    }
    compact["pure_vial_null"] = {
        k: v
        for k, v in result["pure_vial_null"].items()
        if k not in ("delta_ppm", "sse")
    }
    (output_dir / "summary.json").write_text(json.dumps(compact, indent=2) + "\n")
    print("site uncertainty", json.dumps(result["site_uncertainty"]), flush=True)
    print(
        "pure null",
        compact["pure_vial_null"],
        "elapsed seconds",
        result["elapsed_seconds"],
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument(
        "--input",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data/roi_signals.json",
    )
    p.add_argument(
        "--output-dir",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "results",
    )
    args = p.parse_args()
    run(args.input, args.output_dir)
