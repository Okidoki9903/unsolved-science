"""Check archived counts, nested variability, censored moments and the randomization test independently."""

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import io
import json
from math import fsum, isclose, sqrt
from pathlib import Path
from statistics import fmean, pvariance
import zipfile

import numpy as np
import xlrd


def same(a, b):
    if not isclose(a, b, rel_tol=0, abs_tol=2e-9):
        raise ValueError(f"Independent computation differs: {a} vs {b}")


def raw_moments(records, tau):
    """Construct discrete failure masses and the surviving point mass at tau."""
    counts = Counter((age, censored) for age, censored in records)
    risk = len(records)
    survivor = 1.0
    mass = []
    for age in sorted({a for a, flag in counts}):
        if age >= tau:
            break
        p = counts[age, False] / risk
        mass.append((age, survivor * p))
        survivor *= 1 - p
        risk -= counts[age, False] + counts[age, True]
    if risk == 0 and survivor > 1e-12:
        return None
    mass.append((tau, survivor))
    same(fsum(m for t, m in mass), 1)
    return fsum(t * m for t, m in mass), fsum(t * t * m for t, m in mass)


def main(source, table, result, peer_results, receipt):
    expected_zip = "30eb8e7b9a19f172288cb0c1713a0e5ec20b40b95a6e0fa57cf8218d1415d018"
    expected_xls = "05b639dfac9a8f21513139e2306c3fe8c5c5d671e5e1768b1474900ee6d910d6"
    if (
        sha256(source.read_bytes()).hexdigest() != expected_zip
        or sha256(table.read_bytes()).hexdigest() != expected_xls
    ):
        raise ValueError("Source hash mismatch")
    numerical = json.loads(result.read_text())
    with zipfile.ZipFile(source) as z:
        match = [
            n for n in z.namelist() if "/Figure2/" in n and n.endswith("=survival.csv")
        ]
        assert len(match) == 1
        records = list(csv.DictReader(io.StringIO(z.read(match[0]).decode())))
    plate_times = defaultdict(list)
    all_times = defaultdict(list)
    times_with_censors = defaultdict(list)
    totals = Counter()
    for r in records:
        device, plate = r["Device"], r["Plate Name"]
        n = int(r["Event Frequency"])
        time = float(r["Age at Death (d) Raw"])
        censored = r["Censored"] == "1"
        totals[device, censored] += n
        if device == "By Hand":
            continue
        assert r["Technique"] == "Lifespan Machine"
        times_with_censors[device, plate].extend([(time, censored)] * n)
        if not censored:
            all_times[device, plate].extend([time] * n)
            if n == 1 and not r["Event Observation Type"]:
                plate_times[device, plate].append(time)
    sheet = xlrd.open_workbook(str(table)).sheet_by_index(0)
    devices = sorted({k[0] for k in plate_times})
    assert sheet.cell_value(43, 0) == "Figure 2c"
    assert sorted(sheet.cell_value(i, 0) for i in range(45, 55)) == devices
    for j in range(45, 55):
        device = sheet.cell_value(j, 0)
        assert (totals[device, False], totals[device, True]) == tuple(
            int(sheet.cell_value(j, c)) for c in (1, 2)
        )
    assert [totals["By Hand", state] for state in (False, True)] == [
        int(sheet.cell_value(40, c)) for c in (1, 2)
    ]
    assert (numerical["deaths"], numerical["censored"]) == tuple(
        int(sheet.cell_value(41, c)) for c in (1, 2)
    )

    draws_info = []
    for groups, name in [
        (plate_times, "ordinary_deaths"),
        (all_times, "whole_scored_deaths"),
    ]:
        animals = [t for ages in groups.values() for t in ages]
        total = len(animals) * pvariance(animals)
        within = fsum(len(v) * pvariance(v) for v in groups.values())
        by_dev = {
            d: [t for (s, p), times in groups.items() if s == d for t in times]
            for d in devices
        }
        between = fsum(
            len(g) * (fmean(g) - fmean(animals)) ** 2 for g in by_dev.values()
        )
        target = numerical[name]
        same(target["within_plate"], within / total)
        same(target["between_scanners"], between / total)
        same(target["between_plates_within_scanner"], 1 - (within + between) / total)
        same(target["sd_days"], sqrt(pvariance(animals)))
        if name == "ordinary_deaths":
            for d, a in by_dev.items():
                draws_info.append(
                    [
                        len(a),
                        fsum(a),
                        fsum(v * v for v in a),
                        fsum(
                            len(v) * pvariance(v)
                            for (dev, p), v in groups.items()
                            if dev == d
                        ),
                    ]
                )
    bs = np.random.default_rng(10077).choice(len(devices), size=(20_000, len(devices)))
    stats = np.asarray(draws_info)
    bootstrap = []
    for assignments in bs:
        w = np.bincount(assignments, minlength=len(devices))
        n, s, ss, within = w @ stats
        bootstrap.append(within / (ss - s * s / n))
    for i, val in enumerate(np.quantile(bootstrap, [0.025, 0.975])):
        same(float(val), numerical["within_plate_scanner_bootstrap_95"][i])

    ordered = sorted(plate_times)
    ages = np.array([v for k in ordered for v in plate_times[k]])
    n_per_plate = np.array([len(plate_times[k]) for k in ordered])
    n_per_device = np.array(
        [
            sum(len(v) for (dev, p), v in plate_times.items() if dev == d)
            for d in devices
        ]
    )
    plate_starts = np.r_[0, np.cumsum(n_per_plate)[:-1]]
    device_starts = np.r_[0, np.cumsum(n_per_device)[:-1]]
    # For a group of n observations, each leave-one-out residual is n/(n-1) times its centered residual.
    valid = n_per_plate > 1
    include = np.repeat(valid, n_per_plate)
    positions_by_device = [
        slice(int(i), int(i + n)) for i, n in zip(device_starts, n_per_device)
    ]
    device_means = np.repeat(
        np.add.reduceat(ages, device_starts) / n_per_device, n_per_device
    )
    device_factor = np.repeat(n_per_device / (n_per_device - 1), n_per_device)
    denom = int(include.sum())

    def score(y):
        sums = np.add.reduceat(y, plate_starts)
        squares = np.add.reduceat(y * y, plate_starts)
        size = n_per_plate[valid]
        group_error = (size / (size - 1)) ** 2 * (
            squares[valid] - sums[valid] ** 2 / size
        )
        mse_plate = group_error.sum() / denom
        mse_scanner = np.square(((y - device_means) * device_factor)[include]).mean()
        return mse_scanner, mse_plate

    mse_device, mse_plate = score(ages)
    predicted = numerical["predictions"]
    assert denom == predicted["scored"]
    same(sqrt(mse_device), predicted["rmse_scanner"])
    same(sqrt(mse_plate), predicted["rmse_plate"])
    same(
        sqrt(
            np.square(
                (ages[include] - ages.mean()) * len(ages) / (len(ages) - 1)
            ).mean()
        ),
        predicted["rmse_global"],
    )
    rng = np.random.default_rng(10078)
    null = []
    for _ in range(4999):
        adjusted = np.concatenate(
            [rng.permutation(ages[interval]) for interval in positions_by_device]
        )
        a, b = score(adjusted)
        null.append(a - b)
    observed = mse_device - mse_plate
    assert sum(v >= observed for v in null) == numerical["permutation"]["greater_equal"]
    same(float(np.median(null)), numerical["permutation"]["median_mse_gain"])

    test = [(2, False), (4, False), (4, False), (7, False)]
    for tau in (1, 4, 5, 11):
        mu, m2 = raw_moments(test, tau)
        same(mu, fmean(min(t, tau) for t, _ in test))
        same(m2, fmean(min(t, tau) ** 2 for t, _ in test))
    for h in numerical["restricted_survival"]:
        pieces = []
        for (d, p), events in times_with_censors.items():
            moments = raw_moments(events, h["tau_days"])
            if moments is not None:
                pieces.append((len(events), *moments))
        total = sum(v[0] for v in pieces)
        first = fsum(n * m for n, m, q in pieces) / total
        second = fsum(n * q for n, m, q in pieces) / total
        same(h["mean_days"], first)
        same(h["sd_days"], sqrt(second - first**2))
        same(
            h["within_plate"],
            fsum(n * (q - m * m) for n, m, q in pieces) / total / (second - first**2),
        )
        assert total == h["initial_at_risk"] and len(pieces) == h["plates"]
    extension = json.loads(peer_results.read_text())
    n_scanner = np.repeat(n_per_device, n_per_device)
    mean_p = np.repeat(np.add.reduceat(ages, plate_starts) / n_per_plate, n_per_plate)
    ns = n_scanner[include]
    np_ = np.repeat(n_per_plate, n_per_plate)[include]
    yy = ages[include]
    baseline = (device_means[include] * ns - yy) / (ns - 1)
    delta = (mean_p[include] * np_ - yy) / (np_ - 1) - baseline
    group = np.repeat(np.arange(len(devices)), n_per_device)[include]
    mse_mix = 0.0
    for j, fold in enumerate(extension["folds"]):
        assert fold["scanner"] == devices[j]
        train = group != j
        norm = 1 / np.sqrt(np.bincount(group)[group[train]])
        design = (delta[train] * norm)[:, None]
        response = (yy[train] - baseline[train]) * norm
        w = np.clip(np.linalg.lstsq(design, response, rcond=None)[0][0], 0.0, 1.0)
        same(w, fold["plate_weight"])
        se = (baseline[~train] + w * delta[~train] - yy[~train]) ** 2
        same(np.mean(se), fold["mixed_mse"])
        mse_mix += np.sum(se)
    same(sqrt(mse_mix / len(yy)), extension["rmse_mixed"])
    pooled_within = sum(len(v) * pvariance(v) for v in plate_times.values()) / (
        len(ages) - len(plate_times)
    )
    same(
        pooled_within / np.var(ages, ddof=1),
        extension["within_to_total_sample_variance_ratio"],
    )
    receipt.write_text(
        json.dumps(
            dict(
                status="PASS",
                source_totals_from_separate_original_workbook=True,
                scanner_censor_death_pairs_verified=len(devices),
                primary_and_cluster_sensitivities_checked=True,
                scanner_bootstrap_draws=20_000,
                within_scanner_permutations_recalculated=4999,
                independent_kaplan_meier_point_mass_horizons=[12, 14, 16],
                restricted_moment_fixture_horizons=[1, 4, 5, 11],
                independent_weighted_least_squares_peer_folds=len(devices),
            ),
            indent=2,
        )
        + "\n"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "workbook", "result", "peers", "receipt"):
        p.add_argument(key, type=Path)
    a = p.parse_args()
    main(a.archive, a.workbook, a.result, a.peers, a.receipt)
