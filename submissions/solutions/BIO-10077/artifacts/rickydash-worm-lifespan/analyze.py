"""Partition measured wild-type lifespans within plates and evaluate held-out ages."""

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import zipfile

import numpy as np


DIGEST = "30eb8e7b9a19f172288cb0c1713a0e5ec20b40b95a6e0fa57cf8218d1415d018"
MEMBER = "supplementary_data/Figure2/2010_11_23_ten_n2=survival.csv"


def partition(plates, weighting="animal", multiplicities=None):
    """Each row stores device, distribution weight, first and second raw moments."""
    device, counts, means, squares = (np.array(a) for a in zip(*plates))
    device = device.astype(int)
    weights = np.ones(len(counts)) if weighting == "plate" else counts.astype(float)
    if weighting == "scanner":
        weights /= np.bincount(device, weights=weights)[device]
    if multiplicities is not None:
        weights *= np.array(multiplicities)[device]
    weight_by_device = np.bincount(device, weights=weights)
    scanner_sums = np.bincount(device, weights=weights * means)
    scanner_means = scanner_sums / np.where(weight_by_device > 0, weight_by_device, 1)
    grand = np.average(means, weights=weights)
    components = [
        np.average(squares - means**2, weights=weights),
        np.average((means - scanner_means[device]) ** 2, weights=weights),
        np.average((scanner_means[device] - grand) ** 2, weights=weights),
    ]
    total = np.average(squares, weights=weights) - grand**2
    if not np.isclose(total, sum(components), rtol=0, atol=1e-10):
        raise ValueError("Variance identity failed")
    return dict(
        mean_days=float(grand),
        sd_days=float(np.sqrt(total)),
        within_plate_sd_days=float(np.sqrt(components[0])),
        within_plate=float(components[0] / total),
        between_plates_within_scanner=float(components[1] / total),
        between_scanners=float(components[2] / total),
    )


def plate_moments(events, devices):
    groups = defaultdict(list)
    for device, plate, age, count in events:
        groups[device, plate].extend([age] * count)
    return [
        (devices.index(d), len(a), np.mean(a), np.mean(np.square(a)))
        for (d, plate), a in sorted(groups.items())
    ]


def restricted_moments(events, horizon):
    """Integrate the Kaplan–Meier survivor and its time-weighted first moment."""
    observations = defaultdict(lambda: [0, 0])
    for age, censored, count in events:
        observations[age][censored] += count
    at_risk = sum(sum(v) for v in observations.values())
    initial = at_risk
    survival, previous, first, second = 1.0, 0.0, 0.0, 0.0
    for age, (deaths, censored) in sorted(observations.items()):
        stop = min(horizon, age)
        first += survival * (stop - previous)
        second += survival * (stop**2 - previous**2)
        if age >= horizon:
            return initial, first, second
        survival *= 1 - deaths / at_risk
        at_risk -= deaths + censored
        previous = age
    if survival > 1e-12 and previous < horizon:
        return None
    return initial, first, second


def forecast(ages, device, plate, labels):
    dp = np.bincount(device)
    pp = np.bincount(plate)
    score = pp[plate] > 1
    y = ages[score]
    ds = np.bincount(device, weights=ages)[device[score]]
    ps = np.bincount(plate, weights=ages)[plate[score]]
    errors = [
        (np.sum(ages) - y) / (len(ages) - 1) - y,
        (ds - y) / (dp[device[score]] - 1) - y,
        (ps - y) / (pp[plate[score]] - 1) - y,
    ]
    mses = [np.mean(e**2) for e in errors]
    if labels:
        return dict(
            scored=int(score.sum()),
            rmse_global=float(np.sqrt(mses[0])),
            rmse_scanner=float(np.sqrt(mses[1])),
            rmse_plate=float(np.sqrt(mses[2])),
            mse_gain_scanner_to_plate=float(mses[1] - mses[2]),
        )
    return mses[1] - mses[2]


def main(source, destination):
    if sha256(source.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Original ZIP digest differs")
    with zipfile.ZipFile(source) as archive, archive.open(MEMBER) as stream:
        rows = list(csv.DictReader(io.TextIOWrapper(stream)))
    machine = [r for r in rows if r["Technique"] == "Lifespan Machine"]
    if {
        (
            r["Strain"],
            r["Genotype"],
            r["Culturing Temperature"],
            r["Experiment Temperature"],
        )
        for r in machine
    } != {("N2", "CGC Wildtype", "25C", "25C")}:
        raise ValueError("Strain or nominal temperature changed")
    devices = sorted({r["Device"] for r in machine})
    all_deaths, primary = [], []
    plate_events = defaultdict(list)
    totals = Counter()
    for r in machine:
        d, p = r["Device"], r["Plate Name"]
        age = float(r["Age at Death (d) Raw"])
        censored, n = int(r["Censored"]), int(r["Event Frequency"])
        if age < 0 or n <= 0 or censored not in (0, 1):
            raise ValueError("Invalid event")
        totals["censored" if censored else "deaths"] += n
        plate_events[d, p].append((age, censored, n))
        if not censored:
            all_deaths.append((d, p, age, n))
            if n == 1 and r["Event Observation Type"] == "":
                primary.append((d, p, age, n))
    moments = plate_moments(primary, devices)
    base = partition(moments)
    dev = len(devices)
    loo = []
    for j in range(dev):
        mask = np.ones(dev)
        mask[j] = 0
        loo.append(partition(moments, multiplicities=mask)["within_plate"])
    weights = np.random.default_rng(10077).integers(dev, size=(20_000, dev))
    # The total second moment is additive across resampled whole devices.
    m = np.array(moments)
    sufficient = np.array(
        [
            [
                a[:, 1].sum(),
                np.dot(a[:, 1], a[:, 2]),
                np.dot(a[:, 1], a[:, 3]),
                np.dot(a[:, 1], a[:, 3] - a[:, 2] ** 2),
            ]
            for j in range(dev)
            if len(a := m[m[:, 0] == j])
        ]
    )
    count, first, second, within = sufficient[weights].sum(axis=1).T
    bootstrap = within / (second - first**2 / count)
    primary.sort(key=lambda x: (x[0], x[1]))
    plates = sorted({(d, p) for d, p, a, n in primary})
    age = np.array([x[2] for x in primary])
    dcode = np.array([devices.index(x[0]) for x in primary])
    pcode = np.array([plates.index((x[0], x[1])) for x in primary])
    cv = forecast(age, dcode, pcode, True)
    rng = np.random.default_rng(10078)
    blocks = [np.flatnonzero(dcode == j) for j in range(dev)]
    null = []
    shuffled = age.copy()
    for _ in range(4999):
        for block in blocks:
            shuffled[block] = age[block][rng.permutation(len(block))]
        null.append(forecast(shuffled, dcode, pcode, False))
    tail = int(np.sum(np.array(null) >= cv["mse_gain_scanner_to_plate"]))
    horizons = []
    for tau in (12, 14, 16):
        supported = []
        for (d, p), events in sorted(plate_events.items()):
            raw = restricted_moments(events, tau)
            if raw is not None:
                supported.append((devices.index(d), *raw))
        horizons.append(
            dict(
                tau_days=tau,
                plates=len(supported),
                devices=len({r[0] for r in supported}),
                initial_at_risk=sum(r[1] for r in supported),
                **partition(supported),
            )
        )
    result = dict(
        machine_rows=len(machine),
        source_animals=sum(totals.values()),
        deaths=totals["deaths"],
        censored=totals["censored"],
        primary_deaths=len(primary),
        primary_plates=len(plates),
        scanners=dev,
        ordinary_deaths=base,
        within_plate_scanner_bootstrap_95=np.quantile(
            bootstrap, [0.025, 0.975]
        ).tolist(),
        within_plate_leave_scanner_out_range=[min(loo), max(loo)],
        ordinary_equal_plate=partition(moments, "plate"),
        ordinary_equal_scanner=partition(moments, "scanner"),
        whole_scored_deaths=partition(plate_moments(all_deaths, devices)),
        predictions=cv,
        permutation=dict(
            draws=4999,
            greater_equal=tail,
            tail_with_observed=(tail + 1) / 5000,
            median_mse_gain=float(np.median(null)),
        ),
        restricted_survival=horizons,
    )
    destination.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("result", type=Path)
    a = p.parse_args()
    main(a.source, a.result)
