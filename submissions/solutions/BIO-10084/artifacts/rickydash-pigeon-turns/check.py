"""Independent raw-GPS checks and exact within-flock permutation calculations."""

import argparse
from collections import Counter, defaultdict
import csv
from datetime import date
from fractions import Fraction
from functools import lru_cache
from hashlib import file_digest
from itertools import combinations, permutations
import json
import math
from pathlib import Path
import re
from statistics import mean
from zipfile import ZipFile

import numpy as np
import pandas as pd


@lru_cache(maxsize=None)
def day_seconds(s):
    return (date(*map(int, s.split("/"))) - date(1970, 1, 1)).days * 86400


def all_neighbors(mask, radius):
    if len(mask) < 2 * radius + 1:
        return np.zeros_like(mask)
    return (
        np.convolve(mask.astype(int), np.ones(2 * radius + 1, dtype=int), mode="same")
        == 2 * radius + 1
    )


def raw_track(fd):
    data = pd.read_csv(
        fd,
        encoding="latin1",
        usecols=[
            "VALID",
            "UTC DATE",
            "UTC TIME",
            "MS",
            "LATITUDE",
            "N/S",
            "LONGITUDE",
            "E/W",
        ],
        low_memory=False,
    )
    data = data[
        data.VALID.eq("FIXED")
        & data["N/S"].isin(["S", "N"])
        & data["E/W"].isin(["E", "W"])
    ].copy()
    for col in ("MS", "LONGITUDE", "LATITUDE"):
        data[col] = pd.to_numeric(data[col], errors="coerce")
    data = data.dropna()
    hhmmss = data["UTC TIME"].str.split(":", expand=True).astype(int).to_numpy()
    seconds = data["UTC DATE"].map(day_seconds).to_numpy() + hhmmss @ np.array(
        [3600, 60, 1]
    )
    micros = seconds * 1000 + data.MS.to_numpy()
    stamps = np.floor((micros + 100) / 200).astype(np.int64)
    lat = np.radians(
        np.where(data["N/S"].eq("N"), 1, -1) * np.abs(data.LATITUDE.to_numpy())
    )
    lon = np.radians(
        np.where(data["E/W"].eq("W"), -1, 1) * np.abs(data.LONGITUDE.to_numpy())
    )
    lat0 = math.radians(51 + 49 / 60 + 23.48 / 3600)
    lon0 = -math.radians(1 + 21 / 60 + 26.29 / 3600)
    east = 6371008.8 * math.cos(lat0) * (lon - lon0)
    north = 6371008.8 * (lat - lat0)
    frame = pd.DataFrame(dict(t=stamps, x=east, y=north)).loc[
        abs(micros - 200 * stamps) <= 20
    ]
    repeated = frame[frame.duplicated("t", keep=False)]
    if len(repeated):
        extent = repeated.groupby("t")[["x", "y"]].agg(np.ptp)
        frame = frame[~frame.t.isin(extent.index[np.sqrt((extent**2).sum(axis=1)) > 1])]
    frame = frame.drop_duplicates("t").set_index("t").sort_index()
    homes = [5270 * math.sin(math.radians(149.5)), 5270 * math.cos(math.radians(149.5))]
    pos = frame.to_numpy()
    clock = frame.index.to_numpy()
    dep = clock[np.linalg.norm(pos, axis=1) <= 250]
    arr = clock[np.linalg.norm(pos - homes, axis=1) <= 500]
    if not len(dep) or not np.any(arr > dep[0]):
        return None
    end = arr[arr > dep[0]][0]
    begin = dep[dep < end][-1]
    if end - begin < 20:
        return None
    xy = frame.reindex(range(begin, end + 1)).to_numpy()
    vec = np.full_like(xy, np.nan)
    vec[2:-2] = (xy[4:] - xy[:-4]) / 0.8
    speed = np.linalg.norm(vec, axis=1)
    unit = np.divide(
        vec, speed[:, None], out=np.full_like(vec, np.nan), where=speed[:, None] > 0
    )
    radius = np.linalg.norm(xy, axis=1)
    good = (
        all_neighbors(np.isfinite(xy).all(axis=1), 2)
        & (speed >= 5)
        & (speed <= 30)
        & (radius >= 500)
        & (radius <= 4500)
    )
    if not np.any(good):
        return None
    turn = np.full(len(good), np.nan)
    before, after = unit[:-4], unit[4:]
    cross = before[:, 0] * after[:, 1] - before[:, 1] * after[:, 0]
    turn[2:-2] = np.arctan2(cross, np.einsum("ij,ij->i", before, after))
    turn[~all_neighbors(good, 2)] = np.nan
    return int(begin), np.column_stack([xy, unit, turn, good])


def crosscheck_pair(a, b):
    begin = max(a[0], b[0])
    end = min(a[0] + len(a[1]), b[0] + len(b[1]))
    if end - begin < 100:
        return None
    a = a[1][begin - a[0] : end - a[0]]
    b = b[1][begin - b[0] : end - b[0]]
    direction = a[:, 2:4] + b[:, 2:4]
    delta = a[:, :2] - b[:, :2]
    close = (
        (a[:, 5] != 0)
        & (b[:, 5] != 0)
        & (np.linalg.norm(delta, axis=1) <= 50)
        & (np.linalg.norm(direction, axis=1) > 1e-6)
    )
    if close.sum() < 100:
        return None
    dot = np.einsum("ij,ij->i", delta[close], direction[close])
    fronts = (np.sign(dot) + 1).mean() / 2
    result = {"paired_samples": int(len(dot)), "a_front_fraction": float(fronts)}
    t = np.flatnonzero(
        all_neighbors(close & np.isfinite(a[:, 4]) & np.isfinite(b[:, 4]), 5)
    )
    if len(t) < 100:
        return result
    lag = np.arange(-5, 6)
    correlations = []
    alignments = []
    for k in lag:
        c1 = np.corrcoef(a[t, 4], b[t + k, 4])[0, 1]
        c2 = np.corrcoef(b[t, 4], a[t - k, 4])[0, 1]
        correlations.append((c1 + c2) / 2)
        u = np.einsum("ij,ij->i", a[t, 2:4], b[t + k, 2:4])
        v = np.einsum("ij,ij->i", b[t, 2:4], a[t - k, 2:4])
        alignments.append(np.mean((u + v) / 2))

    def best(values):
        idx = lag[np.asarray(values) >= max(values) - 1e-10]
        return (
            int(np.sign(idx[0]) * min(abs(idx)))
            if np.sign(idx[0]) == np.sign(idx[-1])
            else 0
        )

    result.update(
        positions_lag_ticks=best(correlations),
        positions_ticks=len(t),
        positions_peak=max(correlations),
        heading_delay_sign=int(np.sign(best(alignments))),
        heading_lag_seconds=best(alignments) * 0.2,
        heading_peak_alignment=max(alignments),
    )
    return result


def csv_rows(path):
    with path.open(newline="") as fd:
        return list(csv.DictReader(fd))


def audit_gps(archive, folder):
    with archive.open("rb") as fd:
        assert (
            file_digest(fd, "sha256").hexdigest()
            == "7380feccd8c2e4e1675679411d1ee8075cd29ccbd2dada98e317ca88053ffbfa"
        )
    key = lambda r: (int(r["flock"]), int(r["release"]), r["bird_a"], r["bird_b"])
    primary = {
        key(r): r
        for r in csv_rows(folder / "pair-measures.csv")
        if int(r["release"]) >= 7 and int(r["distance_m"]) == 50
    }
    diagnostic = {key(r): r for r in csv_rows(folder / "diagnostic-pairs.csv")}
    by_flock = defaultdict(dict)
    checked = set()
    seen = usable = lags = heading = 0
    with ZipFile(archive) as z:
        for name in z.namelist():
            m = re.fullmatch(r"Data/01_([0-9]{2})_(\w+)_(07|08)\.csv", name)
            if m:
                by_flock[int(m[1]), int(m[3])][m[2]] = name
        for (flock, release), members in sorted(by_flock.items()):
            tracks = {}
            for bird, name in members.items():
                with z.open(name) as fd:
                    track = raw_track(fd)
                seen += 1
                if track is not None:
                    usable += 1
                    tracks[bird] = track
            for a, b in combinations(sorted(tracks), 2):
                k = (flock, release, a, b)
                result = crosscheck_pair(tracks[a], tracks[b])
                if result is None:
                    assert k not in primary
                    continue
                checked.add(k)
                for name in (
                    "paired_samples",
                    "a_front_fraction",
                    "positions_lag_ticks",
                    "positions_ticks",
                    "positions_peak",
                ):
                    col = primary[k][name]
                    if name not in result:
                        assert col == ""
                    else:
                        assert math.isclose(result[name], float(col), abs_tol=2e-9), (
                            k,
                            name,
                            result[name],
                            col,
                        )
                if "positions_lag_ticks" in result:
                    lags += 1
                if k in diagnostic:
                    for name in (
                        "heading_delay_sign",
                        "heading_lag_seconds",
                        "heading_peak_alignment",
                    ):
                        assert math.isclose(
                            result[name], float(diagnostic[k][name]), abs_tol=2e-9
                        )
                    heading += 1
    assert checked == set(primary) and heading == len(diagnostic)
    return dict(
        test_track_files=seen,
        usable_test_tracks=usable,
        raw_geometry_pairs_checked=len(checked),
        raw_turn_lags_and_peaks_checked=lags,
        raw_heading_delays_checked=heading,
    )


def exact_scores(folder):
    roles = defaultdict(list)
    for r in csv_rows(folder / "pair-measures.csv"):
        if r["distance_m"] != "50" or int(r["release"]) > 6:
            continue
        f = int(r["flock"])
        rel = int(r["release"])
        p = float(r["a_front_fraction"])
        roles[f, r["bird_a"], rel].append(p)
        roles[f, r["bird_b"], rel].append(1 - p)
    birds = defaultdict(list)
    for (f, b, rel), values in roles.items():
        if len(values) >= 2:
            birds[f, b].append(mean(values))
    ranks = defaultdict(dict)
    for (f, b), values in birds.items():
        if len(values) >= 3:
            ranks[f][b] = mean(values)
    test = defaultdict(list)
    for row in csv_rows(folder / "diagnostic-pairs.csv"):
        f = int(row["flock"])
        a = row["bird_a"]
        b = row["bird_b"]
        assert (
            abs(ranks[f][a] - float(row["early_a"])) < 1e-12
            and abs(ranks[f][b] - float(row["early_b"])) < 1e-12
        )
        test[f].append(row)

    def sgn(x):
        return int(x > 0) - int(x < 0)

    results = {}
    reference = json.loads((folder / "results.json").read_text())["positions_50"]
    other = json.loads((folder / "diagnostics.json").read_text())
    for measure in ("positions", "heading", "geometry"):
        distribution = Counter({Fraction(0): 1})
        observed = Fraction(0)
        unresolved_half_weight = Fraction(0)
        for f, rows in sorted(test.items()):
            freq = Counter(r["release"] for r in rows)
            scale = [
                Fraction(1, len(test) * len(freq) * freq[r["release"]] * 2)
                for r in rows
            ]
            signs = [
                sgn(float(r["positions_lag_ticks"]))
                if measure == "positions"
                else int(r["heading_delay_sign"])
                if measure == "heading"
                else sgn(float(r["a_front_fraction"]) - 0.5)
                for r in rows
            ]
            labels = list(sorted(ranks[f]))
            assert len(set(ranks[f].values())) == len(labels)
            unresolved_half_weight += sum(d for d, s in zip(scale, signs) if s == 0)

            def score(mapping):
                return sum(
                    d * (1 + s * sgn(mapping[r["bird_a"]] - mapping[r["bird_b"]]))
                    for r, d, s in zip(rows, scale, signs)
                )

            observed += score(ranks[f])
            by_score = Counter()
            for perm in permutations(ranks[f][b] for b in labels):
                by_score[score(dict(zip(labels, perm)))] += 1
            conv = Counter()
            for a, n in distribution.items():
                for b, m in by_score.items():
                    conv[a + b] += n * m
            distribution = conv
        total = sum(distribution.values())
        tail = sum(n for a, n in distribution.items() if a >= observed)
        p = float(Fraction(tail, total))
        reported = reference if measure == "positions" else other[measure]
        assert math.isclose(
            float(observed), reported["equal_flock_score"], abs_tol=1e-12
        )
        assert abs(p - reported["null_tail_p"]) < 0.012
        assert sum(k * n for k, n in distribution.items()) == Fraction(total, 2)
        results[measure] = dict(
            score=str(observed),
            any_pairwise_predictor_score_ceiling=float(1 - unresolved_half_weight),
            best_fixed_flock_order_score=float(max(distribution)),
            latent_direction_accuracy_bounds_if_each_unresolved_is_binary=[
                float(observed - unresolved_half_weight),
                float(observed + unresolved_half_weight),
            ],
            exact_one_sided_permutation_p=p,
            joint_rank_assignments=total,
            tail_assignments=tail,
            distinct_scores=len(distribution),
        )
    return results


def main(archive, folder):
    result = dict(
        raw_check=audit_gps(archive, folder), permutation=exact_scores(folder)
    )
    (folder / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    main(args.archive, args.folder)
