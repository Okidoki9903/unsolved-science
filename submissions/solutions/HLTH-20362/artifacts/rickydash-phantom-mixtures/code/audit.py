#!/usr/bin/env python3
"""Independent numerical and source-data audit. Does not import analyze.py.

The grid/refinement check is numerical evidence, not a proof of global optimality.
"""

from __future__ import annotations
import argparse, hashlib, itertools, json, math, platform, time
from pathlib import Path
import numpy as np
from scipy.io import loadmat
from scipy.optimize import least_squares, minimize

ROOT = Path(__file__).resolve().parents[1]


def run(source_dir=None, run_dir=ROOT):
    started = time.monotonic()
    data = json.loads((run_dir / "data/roi_signals.json").read_text())
    results = json.loads((run_dir / "results/analysis.json").read_text())
    rows = data["rows"]
    bykey = {r["roi_key"]: r for r in rows}
    assert len(rows) == 308 and len({r["acquisition"] for r in rows}) == 28
    assert len(bykey) == 308
    pixels = np.load(run_dir / "data/roi_pixels.npz")
    sample_count = 0
    maximum_mean_discrepancy = 0.0
    for r in rows:
        raw = pixels[r["roi_key"]]
        assert raw.shape[1:] == (3, 6)
        assert raw.shape[0] == r["variants"]["primary"]["n_pixels_per_slice"]
        actual = np.abs(raw).mean(axis=(0, 1))
        expected = np.array(r["variants"]["primary"]["mean_magnitude"])
        maximum_mean_discrepancy = max(
            maximum_mean_discrepancy, float(abs(actual - expected).max())
        )
        np.testing.assert_allclose(actual, expected, rtol=2e-15, atol=1e-10)
        np.testing.assert_allclose(
            np.median(np.abs(raw), axis=(0, 1)),
            r["variants"]["primary"]["median_magnitude"],
            rtol=2e-15,
            atol=1e-10,
        )
        sample_count += raw.size
    source_pixel_checks = 0
    manifest = json.loads((run_dir / "data/source_manifest.json").read_text())
    if source_dir is not None:
        source_dir = Path(source_dir)
        for source in manifest["files"]:
            p = source_dir / source["file"]
            rawbytes = p.read_bytes()
            assert hashlib.sha256(rawbytes).hexdigest() == source["sha256"]
            assert len(rawbytes) == source["bytes"]
            mat = loadmat(p, simplify_cells=True)
            im = mat["imDataAll"]["images"]
            xx, yy = np.indices(im.shape[:2])
            for r in [x for x in rows if x["source_file"] == source["file"]]:
                assert r["field_tesla"] == float(mat["imDataAll"]["FieldStrength"])
                assert r["nominal_field_tesla"] == (
                    1.5 if "_1p5T_" in source["file"] else 3.0
                )
                for variant in ("small", "primary", "large"):
                    radius = r["variants"][variant]["radius_pixels"]
                    mask = (xx - r["center_x"]) ** 2 + (
                        yy - r["center_y"]
                    ) ** 2 < radius**2
                    samples = im[mask]
                    np.testing.assert_allclose(
                        abs(samples).mean(axis=(0, 1)),
                        r["variants"][variant]["mean_magnitude"],
                        rtol=2e-15,
                        atol=1e-10,
                    )
                    assert (
                        float(np.median(mat["fwmc_ff"][mask]))
                        == r["variants"][variant]["published_pdff_median_pp"]
                    )
                    if variant == "primary":
                        np.testing.assert_array_equal(samples, pixels[r["roi_key"]])
                        source_pixel_checks += samples.size
    # Build the model independently using explicit cos/sin, rather than complex exp.
    amplitudes = np.array([0.087, 0.694, 0.128, 0.004, 0.039, 0.048])
    shifts = np.array([-3.8, -3.4, -2.6, -1.94, -0.39, 0.60])

    def spectrum(r, delta):
        phase = (
            2
            * np.pi
            * np.outer(
                r["te_seconds"], (shifts - delta) * 42.57747892 * r["field_tesla"]
            )
        )
        return np.cos(phase) @ amplitudes, np.sin(phase) @ amplitudes

    def normalized(r, variant="primary", statistic="mean_magnitude"):
        v = np.array(r["variants"][variant][statistic])
        return v / v.max()

    def loss(r, delta, f, rate, variant="primary", statistic="mean_magnitude"):
        real, imag = spectrum(r, delta)
        model = np.hypot(1 - f + f * real, f * imag) * np.exp(
            -rate * np.array(r["te_seconds"])
        )
        y = normalized(r, variant, statistic)
        amplitude = (model @ y) / (model @ model)
        return float(np.sum((y - amplitude * model) ** 2))

    # Independently fit delta and eight relaxation rates jointly; known fractions.
    joint_deltas = {}
    calibration_max_delta_difference = 0.0
    for key, result in results["results"].items():
        variant = "primary" if key.startswith("primary") else key.split("_")[0]
        statistic = (
            "median_magnitude" if key.endswith("median_magnitude") else "mean_magnitude"
        )
        training = [bykey[k] for k in result["calibration"]["training_roi_keys"]]
        assert len(training) == 8
        assert all(
            r["site"] == 1
            and r["visit"] == "begin"
            and r["nominal_fraction"] in (0.053, 0.413)
            for r in training
        )

        def residual(theta):
            delta = theta[0]
            res = []
            for r, rate in zip(training, theta[1:]):
                re, im = spectrum(r, delta)
                f = r["nominal_fraction"]
                model = np.hypot(1 - f + f * re, f * im) * np.exp(
                    -rate * np.array(r["te_seconds"])
                )
                y = normalized(r, variant, statistic)
                a = (model @ y) / (model @ model)
                res.extend(a * model - y)
            return np.array(res)

        fits = [
            least_squares(
                residual,
                [d] + [30.0] * 8,
                bounds=([-0.2] + [0.0] * 8, [0.3] + [300.0] * 8),
                x_scale=[0.1] + [30.0] * 8,
                ftol=1e-13,
                xtol=1e-13,
                gtol=1e-13,
                max_nfev=1000,
            )
            for d in (-0.15, 0.05, 0.25)
        ]
        fit = min(fits, key=lambda fit: fit.fun @ fit.fun)
        discrepancy = abs(fit.x[0] - result["calibration"]["delta_ppm"])
        assert discrepancy < 2e-7, (key, discrepancy)
        assert (
            abs(
                float(fit.fun @ fit.fun)
                - result["calibration"]["normalized_signal_sse"]
            )
            < 2e-10
        )
        calibration_max_delta_difference = max(
            calibration_max_delta_difference, float(discrepancy)
        )
        joint_deltas[key] = float(fit.x[0])
    primary = results["results"]["primary_mean_magnitude"]
    test = [r for r in primary["records"] if r["cohort"] == "external_site_holdout"]
    assert len(test) == 160 and len({r["site"] for r in test}) == 5
    assert set(r["site"] for r in test) == {2, 3, 4, 5, 6}
    assert all(
        sum(r["nominal_field_tesla"] == b for r in test) == 80 for b in (1.5, 3.0)
    )
    assert set(r["nominal_fraction"] for r in test) == {
        0.0,
        0.026,
        0.079,
        0.105,
        0.157,
        0.209,
        0.312,
        0.514,
    }
    assert not set(r["roi_key"] for r in test) & set(
        primary["calibration"]["training_roi_keys"]
    )
    temporal = [r for r in primary["records"] if r["cohort"] == "temporal_holdout"]
    assert len(temporal) == 32 and all(
        r["site"] == 1 and r["visit"] == "end" for r in temporal
    )
    # Coarse exhaustive parameter grid, then independent simplex refinement.
    fgrid = np.linspace(0, 0.60, 241)
    rgrid = np.linspace(0, 300, 121)
    ff, rr = np.meshgrid(fgrid, rgrid, indexing="ij")
    ff = ff.ravel()
    rr = rr.ravel()
    max_fraction_difference = 0.0
    max_sse_difference = 0.0
    audit_fit_count = 0
    deltas = {
        "standard_3p4ppm": 0.0,
        "fixed_room_3p5ppm": 0.1,
        "calibrated": primary["calibration"]["delta_ppm"],
    }
    for record in primary["records"]:
        row = bykey[record["roi_key"]]
        t = np.array(row["te_seconds"])
        y = normalized(row)
        for method, delta in deltas.items():
            re, im = spectrum(row, delta)
            model = np.hypot(
                1 - ff[:, None] + ff[:, None] * re, ff[:, None] * im
            ) * np.exp(-rr[:, None] * t)
            dot = model @ y
            norm = np.sum(model * model, axis=1)
            costs = np.sum(y * y) - dot * dot / norm
            seeds = []
            for index in np.argsort(costs):
                seed = np.array([ff[index], rr[index]])
                if all(
                    abs(seed[0] - old[0]) > 0.02 or abs(seed[1] - old[1]) > 20
                    for old in seeds
                ):
                    seeds.append(seed)
                if len(seeds) == 3:
                    break
            # Always include both rate boundaries, where weak-decay data may land.
            for boundary in (0.0, 300.0):
                subset = np.where(rr == boundary)[0]
                index = subset[np.argmin(costs[subset])]
                seeds.append(np.array([ff[index], rr[index]]))
            fits = [
                minimize(
                    lambda theta: loss(row, delta, *theta),
                    seed,
                    method="Nelder-Mead",
                    bounds=[(0, 0.6), (0, 300)],
                    options={"xatol": 2e-9, "fatol": 1e-14, "maxiter": 1000},
                )
                for seed in seeds
            ]
            fit = min(fits, key=lambda x: x.fun)
            # A simplex can collapse on f=0. Independently search scaled coordinates
            # with Powell as well; do not use the reported fit as a starting point.
            for seed in seeds[:3]:
                powell = minimize(
                    lambda z: loss(row, delta, z[0], 100 * z[1]),
                    [seed[0], seed[1] / 100],
                    method="Powell",
                    bounds=[(0, 0.6), (0, 3)],
                    options={"xtol": 1e-12, "ftol": 1e-13, "maxiter": 1000},
                )
                if powell.fun < fit.fun:
                    powell.x = np.array([powell.x[0], 100 * powell.x[1]])
                    fit = powell
            reported = record["estimates"][method]
            difference = abs(float(fit.x[0]) - reported["fraction"])
            cost_difference = abs(float(fit.fun) - reported["normalized_signal_sse"])
            assert cost_difference < 1e-9, (
                record["roi_key"],
                method,
                cost_difference,
                fit.x.tolist(),
                reported,
            )
            assert difference < 2e-5, (record["roi_key"], method, difference)
            max_fraction_difference = max(max_fraction_difference, difference)
            max_sse_difference = max(max_sse_difference, cost_difference)
            audit_fit_count += 1
    # Recompute physical-unit summaries and all five-site resamples independently.
    scores = {}
    for method in deltas:
        errors = np.array(
            [
                100 * (r["estimates"][method]["fraction"] - r["nominal_fraction"])
                for r in test
            ]
        )
        scores[method] = float(np.linalg.norm(errors) / math.sqrt(len(errors)))
        np.testing.assert_allclose(
            scores[method],
            primary["summary"]["external_site_holdout"][method]["rmse_pp"],
            atol=1e-12,
        )
    assert scores["calibrated"] < scores["standard_3p4ppm"]
    assert scores["calibrated"] >= scores["fixed_room_3p5ppm"]
    # Exact magnitude invariance under a common fat frequency translation at f=0 or 1.
    largest_null_difference = 0.0
    for row in rows:
        for f in (0.0, 1.0):
            re0, im0 = spectrum(row, 0.0)
            base = np.hypot(1 - f + f * re0, f * im0)
            for delta in np.linspace(-0.2, 0.3, 31):
                re, im = spectrum(row, delta)
                current = np.hypot(1 - f + f * re, f * im)
                largest_null_difference = max(
                    largest_null_difference, float(abs(current - base).max())
                )
    assert largest_null_difference < 1e-13
    pixels.close()
    source_hashes = {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted((ROOT / "code").glob("*.py"))
    }
    receipt = {
        "status": "PASS",
        "problem_id": "HLTH-20362",
        "vial_roi_count": len(rows),
        "complex_source_samples_recomputed": sample_count,
        "full_source_files_verified": 28 if source_dir else 0,
        "complex_samples_compared_to_full_source": source_pixel_checks,
        "maximum_mean_magnitude_roundtrip_difference": maximum_mean_discrepancy,
        "independent_primary_fit_count": audit_fit_count,
        "grid_points_per_fit": len(ff),
        "simplex_refinements_per_fit": 5,
        "powell_refinements_per_fit": 3,
        "maximum_fraction_disagreement": max_fraction_difference,
        "maximum_sse_disagreement": max_sse_difference,
        "joint_delta_estimates_ppm": joint_deltas,
        "maximum_joint_delta_disagreement_ppm": calibration_max_delta_difference,
        "maximum_pure_vial_magnitude_invariance_difference": largest_null_difference,
        "source_roi_sha256": hashlib.sha256(
            (run_dir / "data/roi_signals.json").read_bytes()
        ).hexdigest(),
        "checked_code_sha256": source_hashes,
        "elapsed_seconds": time.monotonic() - started,
        "limitations": [
            "Numerical grid and refinement are not a global proof",
            "Vial identities use released reconstruction rank",
            "Construction fractions are not independently certified references",
            "Five external sites; no patient or population validation",
        ],
    }
    (run_dir / "results/audit_receipt.json").write_text(
        json.dumps(receipt, indent=2) + "\n"
    )
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--source-dir", type=Path)
    p.add_argument("--run-dir", type=Path, default=ROOT)
    args = p.parse_args()
    run(args.source_dir, args.run_dir)
