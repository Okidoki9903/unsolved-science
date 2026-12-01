#!/usr/bin/env python3
"""Reconstruct and compare campaign-conditioned scaling in Supplementary Table S1."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re

import numpy as np
from pypdf import PdfReader


ROW = re.compile(r"^([0-9][\w-]+)\s+(\d+)\s+(\d+\.\d)\s+"
                 r"(\d+\.\d{3})\s+(\d+\.\d)\s+(\d+\.\d)$")
COLUMNS = ["id", "birds", "flock_length_m", "polarization", "mean_speed_mps",
           "speed_correlation_length_m", "campaign"]


def extract(path):
    page = PdfReader(path).pages[10].extract_text()
    content = page.split("Table S1. Experimental data.")[0]
    rows = []
    for line in content.splitlines():
        found = ROW.fullmatch(line.strip())
        if not found:
            continue
        event, n, length, pol, speed, corr = found.groups()
        campaign = 0 if "-" in event else 1 if event.startswith("2011") else 2
        rows.append((event, int(n), float(length), float(pol), float(speed), float(corr),
                     campaign))
    assert len({r[0] for r in rows}) == 45
    assert Counter(r[-1] for r in rows) == {0: 24, 1: 13, 2: 8}
    return rows


def demean(values, campaign):
    return values - np.array([values[campaign == g].mean() for g in campaign])


def slope(x, y):
    centered_x = x - x.mean()
    centered_y = y - y.mean()
    return np.dot(centered_x, centered_y) / np.dot(centered_x, centered_x)


def stats(x, y, campaign):
    xw, yw = demean(x, campaign), demean(y, campaign)
    total = np.mean((x - x.mean()) * (y - y.mean()))
    within = np.mean(xw * yw)
    return {
        "pooled_slope": slope(x, y),
        "campaign_slope": slope(xw, yw),
        "total_covariance": total,
        "within_campaign_covariance": within,
        "between_campaign_covariance": total - within,
        "individual_campaign_slopes": [slope(x[campaign == g], y[campaign == g])
                                       for g in range(3)],
    }


def log_rounding_bound(raw_x, raw_y, tolerance_x, tolerance_y, campaign=None):
    x, y = np.log(raw_x), np.log(raw_y)
    lower_x = np.linalg.norm(x - np.log(raw_x - tolerance_x))
    lower_y = np.linalg.norm(y - np.log(raw_y - tolerance_y))
    px, py = (x - x.mean(), y - y.mean()) if campaign is None else (
        demean(x, campaign), demean(y, campaign)
    )
    norm_x, norm_y = np.linalg.norm(px), np.linalg.norm(py)
    covariance = np.dot(px, py)
    variation = norm_x * lower_y + norm_y * lower_x + lower_x * lower_y
    low_denominator = (norm_x - lower_x)**2
    high_denominator = (norm_x + lower_x)**2
    assert norm_x > lower_x
    corners = [n / d for n in (covariance - variation, covariance + variation)
               for d in (low_denominator, high_denominator)]
    return [np.floor(min(corners) * 1e6) / 1e6, np.ceil(max(corners) * 1e6) / 1e6]


def cluster_resampling(x, y, campaigns, clusters, replications):
    rng = np.random.default_rng(1052022)
    pieces = [[np.flatnonzero(clusters == group)
               for group in np.unique(clusters[campaigns == c])]
              for c in range(3)]
    matches = []
    for _ in range(replications):
        groups = [np.concatenate([group[k] for k in rng.integers(len(group), size=len(group))])
                  for group in pieces]
        take = np.concatenate(groups)
        pooled = slope(x[take], y[take])
        xc, yc = demean(x[take], campaigns[take]), demean(y[take], campaigns[take])
        matches.append((pooled, slope(xc, yc)))
    endpoints = np.quantile(matches, [0.025, 0.975], axis=0).T
    return {"pooled": endpoints[0].tolist(), "campaign": endpoints[1].tolist()}


def linear_fit(table, outcome, offset):
    beta = np.linalg.lstsq(table, outcome - offset, rcond=None)[0]
    return offset + table @ beta


def cv_log_scale(x, y, campaign, clusters):
    indicator = np.eye(3)[campaign]
    options = {
        "shared_proportional": (np.ones((len(x), 1)), x),
        "campaign_proportional": (indicator, x),
        "pooled_power": (np.c_[np.ones(len(x)), x], np.zeros(len(x))),
        "parallel_campaign_powers": (np.c_[indicator, x], np.zeros(len(x))),
        "separate_campaign_powers": (np.c_[indicator, indicator*x[:, None]], np.zeros(len(x))),
    }
    scores = {}
    for label, (design, offset) in options.items():
        residual = y - linear_fit(design, y, offset)
        errors = np.zeros(len(x))
        for cluster in np.unique(clusters):
            hold = clusters == cluster
            d = design[~hold]
            beta = np.linalg.lstsq(d, y[~hold] - offset[~hold], rcond=None)[0]
            assert np.linalg.matrix_rank(d) == d.shape[1]
            errors[hold] = y[hold] - offset[hold] - design[hold] @ beta
        k = design.shape[1] + 1  # count the Gaussian scale parameter as well
        n = len(x)
        aicc = n*np.log(np.mean(residual**2)) + 2*k + 2*k*(k+1)/(n-k-1)
        scores[label] = {"in_sample_log_rmse": np.sqrt(np.mean(residual**2)),
                         "heldout_log_rmse": np.sqrt(np.mean(errors**2)),
                         "heldout_geometric_fold_error": np.exp(np.sqrt(np.mean(errors**2))),
                         "aicc_common_constant_omitted": aicc}
    return scores


def raw_metres(length, corr, clusters):
    y = corr
    scores = {}
    designs = {
        "proportional": length[:, None],
        "affine": np.c_[np.ones(len(length)), length],
    }
    for label, design in designs.items():
        coefficients = np.linalg.lstsq(design, y, rcond=None)[0]
        errors = np.zeros(len(y))
        for group in np.unique(clusters):
            hold = clusters == group
            fitted = np.linalg.lstsq(design[~hold], y[~hold], rcond=None)[0]
            errors[hold] = y[hold] - design[hold] @ fitted
        scores[label] = {"coefficients": coefficients.tolist(),
                         "heldout_rmse_m": np.sqrt(np.mean(errors**2))}
    return scores


def analyze(rows):
    raw = np.array([r[1:-1] for r in rows])
    n, length, _, speed, corr = raw.T
    campaign = np.array([r[-1] for r in rows])
    clusters = np.array([r[0].split("-")[0] if r[-1] == 0 else r[0].split("_")[0]
                         for r in rows])
    correlation_result = stats(np.log(length), np.log(corr), campaign)
    speed_result = stats(np.log(n), np.log(speed), campaign)
    for output, x, y, dx, dy in (
        (correlation_result, length, corr, 0.05, 0.05),
        (speed_result, n, speed, 0.5, 0.05),
    ):
        output["rounding_bound_pooled"] = log_rounding_bound(x, y, dx, dy)
        output["rounding_bound_campaign"] = log_rounding_bound(x, y, dx, dy, campaign)
        output["group_bootstrap_95"] = cluster_resampling(
            np.log(x), np.log(y), campaign, clusters, 5000
        )
    size_sensitivity = {}
    for label, include in (("omit_2019_2020", campaign < 2),
                           ("length_at_least_5m", length >= 5),
                           ("length_at_least_10m", length >= 10)):
        x, y, c = np.log(length[include]), np.log(corr[include]), campaign[include]
        size_sensitivity[label] = {
            "n": int(sum(include)), "pooled_power_exponent": slope(x, y),
            "campaign_power_exponent": slope(demean(x, c), demean(y, c)),
        }
    return {
        "campaign_count": len(set(campaign)),
        "table_rows": len(n),
        "identifier_groups": len(set(clusters)),
        "campaign_summary": [
            {
                "n": int(sum(campaign == c)),
                "birds_range": [int(min(n[campaign == c])), int(max(n[campaign == c]))],
                "length_range_m": [min(length[campaign == c]), max(length[campaign == c])],
                "average_reported_speed_mps": np.mean(speed[campaign == c]),
                "median_xi_over_length": np.median(corr[campaign == c]/length[campaign == c]),
            }
            for c in range(3)
        ],
        "correlation_length_elasticity": correlation_result,
        "correlation_length_model_errors": cv_log_scale(
            np.log(length), np.log(corr), campaign, clusters
        ),
        "raw_metres_model_errors": raw_metres(length, corr, clusters),
        "size_sensitivity": size_sensitivity,
        "mean_speed_elasticity": speed_result,
    }


def rounded(value):
    if isinstance(value, float):
        return round(value, 10)
    if isinstance(value, dict):
        return {key: rounded(item) for key, item in value.items()}
    if isinstance(value, list):
        return [rounded(item) for item in value]
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("supplement", type=Path)
    parser.add_argument("--table", type=Path)
    args = parser.parse_args()
    rows = extract(args.supplement)
    if args.table:
        with args.table.open("w", newline="") as file:
            writer = csv.writer(file, lineterminator="\n")
            writer.writerow(COLUMNS)
            writer.writerows(rows)
    results = analyze(rows)
    results["supplement_sha256"] = sha256(args.supplement.read_bytes()).hexdigest()
    print(json.dumps(rounded(results), indent=2))


if __name__ == "__main__":
    main()
