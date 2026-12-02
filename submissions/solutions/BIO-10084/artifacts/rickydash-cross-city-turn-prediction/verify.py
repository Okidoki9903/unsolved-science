"""Direct row geometry, future-coordinate intervention, and independent ridge replay."""

import csv
import json
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import lstsq

from features import HORIZONS, MODELS, build, design
from tracks import flights


def angle_between(a, b):
    return np.arctan2(a[0] * b[1] - a[1] * b[0], np.dot(a, b))


def scalar_window(x, b, i, start, end):
    part = x[i + start : i + end + 1, b]
    vec = part[-1, :2] - part[0, :2]
    length = np.linalg.norm(vec)
    s = length * 5 / (end - start)
    flags = np.nan_to_num(part[:, 2], nan=0).sum()
    return (
        vec / length if length > 0 else np.full(2, np.nan),
        s,
        bool(flags >= (end - start + 1) * 0.6 and 5 <= s <= 35),
    )


def manual_check(x, first, names, r, k):
    i = int(r["cs"][k] // 20 - first)
    b = names.index(r["birds"][k])
    current, speed, good = scalar_window(x, b, i, -4, 0)
    assert good
    phi = np.arctan2(current[1], current[0])
    rot = np.array([[np.cos(phi), np.sin(phi)], [-np.sin(phi), np.cos(phi)]])
    older = [scalar_window(x, b, i, -lag - 4, -lag) for lag in (4, 8, 16)]
    signals = []
    disps = []
    dist = []
    for j in range(len(names)):
        if j == b:
            continue
        head, s, ok = scalar_window(x, j, i, -4, 0)
        previous, old_speed, old_ok = scalar_window(x, j, i, -8, -4)
        d = x[i, j, :2] - x[i, b, :2]
        if ok and old_ok and np.linalg.norm(d) <= 100:
            change = angle_between(previous, head)
            signals.append(
                [*(rot @ head), np.cos(change), np.sin(change), s, s - old_speed]
            )
            disps.append(rot @ d)
            dist.append(np.linalg.norm(d))
    near = int(np.argmin(dist))
    geom = [
        *disps[near],
        dist[near],
        *np.mean(disps, axis=0),
        np.sqrt(np.mean(np.square(dist))),
        len(dist),
    ]
    np.testing.assert_allclose(r["geometry"][k], geom, rtol=0, atol=1e-9)
    np.testing.assert_allclose(r["nearest"][k], signals[near], rtol=0, atol=1e-9)
    np.testing.assert_allclose(
        r["companions"][k], np.mean(signals, axis=0), rtol=0, atol=1e-9
    )
    for j, h in enumerate(HORIZONS):
        y, _, ok = scalar_window(x, b, i, 5 * h, 5 * h + 5)
        assert ok
        np.testing.assert_allclose(r["y"][k, j], rot @ y, rtol=0, atol=1e-9)
        features = [speed]
        for v, s, valid in older:
            assert valid
            a = angle_between(v, current)
            features.extend([np.cos(a), np.sin(a), s])
        for lag, (v, _, _) in zip((0.8, 1.6), older[:2], strict=True):
            a = angle_between(v, current) * (h + 0.9) / lag
            features.extend([np.cos(a), np.sin(a)])
        np.testing.assert_allclose(r["own"][k, j], features, rtol=0, atol=1e-9)


def independent_qr(train, model, j):
    mats = [design(r, model, j) for r in train]
    x = np.vstack(mats)
    y = np.vstack([r["y"][:, j] for r in train])
    weights = np.concatenate([np.full(len(a), 1 / (len(mats) * len(a))) for a in mats])
    xbar = np.average(x, axis=0, weights=weights)
    sd = np.sqrt(np.average((x - xbar) ** 2, axis=0, weights=weights))
    sd[sd < 1e-12] = 1
    ybar = np.average(y, axis=0, weights=weights)
    offset = np.sqrt(weights)[:, None]
    reg = np.sqrt(0.001) * np.eye(x.shape[1])
    lhs = np.vstack([(x - xbar) / sd * offset, reg])
    rhs = np.vstack([(y - ybar) * offset, np.zeros((x.shape[1], 2))])
    coef, _, _, _ = lstsq(lhs, rhs, lapack_driver="gelsy", check_finite=True)
    return coef, xbar, sd, ybar


def main(source, dest):
    records = {}
    checked_rows = 0
    interventions = 0
    for camp, flight, names, first, grid, _ in flights(source):
        r = build(names, first, grid)
        if r is None:
            continue
        records[camp, flight] = r
        for k in np.linspace(0, len(r["y"]) - 1, 12, dtype=int):
            manual_check(grid, first, names, r, k)
            checked_rows += 1
        if flight in ("ff7", "ffA4"):
            # Reflect future positions through the origin. The target reverses,
            # while past coordinates are byte-identical.
            from collections import Counter

            bird = Counter(r["birds"]).most_common(1)[0][0]
            where = np.flatnonzero(r["birds"] == bird)
            k = where[len(where) // 2]
            t = r["cs"][k]
            copy = grid.copy()
            copy[int(t // 20 - first) + 1 :, :, :2] *= -1
            re = build(names, first, copy)
            candidates = np.flatnonzero((re["birds"] == bird) & (re["cs"] == t))
            assert len(candidates) == 1
            kk = candidates[0]
            for key in ("own", "geometry", "nearest", "companions"):
                np.testing.assert_array_equal(r[key][k], re[key][kk])
            np.testing.assert_allclose(r["y"][k], -re["y"][kk], atol=1e-12)
            interventions += 1
    assert interventions == 2
    with (dest / "per-flight.csv").open() as f:
        expected = {
            (r["campaign"], r["flight"], int(r["horizon"]), r["model"]): float(
                r["error_deg"]
            )
            for r in csv.DictReader(f)
        }
    checked = 0
    maxdiff = 0
    for campaign in ("D1", "D2"):
        train = [r for (c, _), r in records.items() if c != campaign]
        test = {k: r for k, r in records.items() if k[0] == campaign}
        for j, h in enumerate(HORIZONS):
            for model in MODELS:
                coef, mu, sd, ym = independent_qr(train, model, j)
                for (c, f), r in test.items():
                    pred = (design(r, model, j) - mu) / sd @ coef + ym
                    if np.min(np.linalg.norm(pred, axis=1)) < 1e-14:
                        raise ValueError("Near-zero prediction")
                    ang = np.arctan2(pred[:, 1], pred[:, 0])
                    y = r["y"][:, j]
                    difference = ang - np.arctan2(y[:, 1], y[:, 0])
                    score = float(
                        np.rad2deg(abs(np.angle(np.exp(1j * difference)))).mean()
                    )
                    err = abs(score - expected[c, f, h, model])
                    maxdiff = max(maxdiff, err)
                    assert err < 1e-8
                    checked += 1
    assert checked == len(expected)
    receipt = {
        "independent_window_calculations": checked_rows,
        "opposed_future_tests": interventions,
        "independent_QR_flight_scores": checked,
        "max_angular_discrepancy_below_degrees": 1e-8,
    }
    (dest / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt, "observed maximum", maxdiff)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
