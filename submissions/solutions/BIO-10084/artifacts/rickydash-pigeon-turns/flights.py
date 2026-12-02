"""Build pair-level geometry and relative turning measurements from original 5 Hz pigeon tracks."""

import argparse
from collections import defaultdict
from hashlib import file_digest
from itertools import combinations
import json
from pathlib import Path
import re
from zipfile import ZipFile

import numpy as np
import pandas as pd
from scipy.ndimage import minimum_filter1d


SHA256 = "7380feccd8c2e4e1675679411d1ee8075cd29ccbd2dada98e317ca88053ffbfa"
TRACK = re.compile(r"Data/01_(\d{2})_([A-Za-z0-9]+)_(\d{2})[.]csv$")
R = 6_371_008.8
LAT0 = 51 + 49 / 60 + 23.48 / 3600
LON0 = -(1 + 21 / 60 + 26.29 / 3600)
HOME = 5270 * np.array([np.sin(np.radians(149.5)), np.cos(np.radians(149.5))])
SOURCE_URL = "https://zenodo.org/api/records/4943714/files/Data.zip/content"
FIELDS = [
    "UTC DATE",
    "UTC TIME",
    "MS",
    "LATITUDE",
    "N/S",
    "LONGITUDE",
    "E/W",
    "VALID",
    "HEADING",
]


def shift(x, k):
    """Return x[t+k] for each t, with missing edges."""
    out = np.roll(x, -k)
    if k > 0:
        out[-k:] = np.nan
    elif k < 0:
        out[:-k] = np.nan
    return out


def contiguous(mask, radius):
    return minimum_filter1d(
        mask.astype(np.uint8), 2 * radius + 1, mode="constant", cval=0
    ).astype(bool)


def wrapped_delta(h):
    delta = shift(h, 2) - shift(h, -2)
    return np.arctan2(np.sin(delta), np.cos(delta))


def prepare(file):
    source = pd.read_csv(file, usecols=FIELDS, encoding="latin1", low_memory=False)
    receipt = {
        "rows": len(source),
        "valid_coordinates": 0,
        "inconsistent_duplicate_ticks": 0,
    }
    frame = source[source.VALID.eq("FIXED")].copy()
    for field in ["MS", "LATITUDE", "LONGITUDE", "HEADING"]:
        frame[field] = pd.to_numeric(frame[field], errors="coerce")
    stamp = pd.to_datetime(
        frame["UTC DATE"] + " " + frame["UTC TIME"],
        format="%Y/%m/%d %H:%M:%S",
        errors="coerce",
    )
    good = (
        stamp.notna()
        & frame.MS.notna()
        & frame.LATITUDE.notna()
        & frame.LONGITUDE.notna()
    )
    good &= frame["N/S"].isin(["N", "S"]) & frame["E/W"].isin(["E", "W"])
    frame = frame.loc[good].copy()
    millis = stamp.loc[good].array.as_unit("ms").asi8 + frame.MS.to_numpy()
    ticks = np.rint(millis / 200).astype(np.int64)
    frame["tick"] = ticks
    frame = frame[abs(millis - 200 * ticks) <= 20].copy()
    latitude = frame.LATITUDE.abs() * np.where(frame["N/S"] == "S", -1, 1)
    longitude = frame.LONGITUDE.abs() * np.where(frame["E/W"] == "W", -1, 1)
    frame["x"] = R * np.cos(np.radians(LAT0)) * np.radians(longitude - LON0)
    frame["y"] = R * np.radians(latitude - LAT0)
    # Compass heading increases clockwise from north. Convert to a mathematical angle.
    frame["logger"] = np.radians(
        90 - frame.HEADING.where(frame.HEADING.between(0, 360))
    )
    keep = frame[["tick", "x", "y", "logger"]].set_index("tick").sort_index()
    if keep.index.has_duplicates:
        dup = keep[keep.index.duplicated(keep=False)].groupby(level=0)
        spread = dup.max() - dup.min()
        contradictory = spread.index[np.hypot(spread.x, spread.y) > 1]
        receipt["inconsistent_duplicate_ticks"] = len(contradictory)
        keep = keep[~keep.index.isin(contradictory)]
        keep = keep[~keep.index.duplicated(keep="first")]
    receipt["valid_coordinates"] = len(keep)
    release = keep.index[np.hypot(keep.x, keep.y) <= 250]
    home = keep.index[np.hypot(keep.x - HOME[0], keep.y - HOME[1]) <= 500]
    arrivals = home[home > release[0]] if len(release) else []
    if not len(arrivals):
        receipt["status"] = "release_to_home_not_observed"
        return None, receipt
    end = int(arrivals[0])
    start = int(release[release < end][-1])
    if end - start < 20:
        receipt["status"] = "short_segment"
        return None, receipt
    direct = keep.reindex(np.arange(start, end + 1))
    x, y, logged = direct.to_numpy().T
    dx = shift(x, 2) - shift(x, -2)
    dy = shift(y, 2) - shift(y, -2)
    speed = np.hypot(dx, dy) / 0.8
    h = np.arctan2(dy, dx)
    valid = (
        contiguous(np.isfinite(x) & np.isfinite(y), 2) & (speed >= 5) & (speed <= 30)
    )
    radius = np.hypot(x, y)
    valid &= (radius >= 500) & (radius <= 4500)
    turn = wrapped_delta(h)
    turn_logged = wrapped_delta(logged)
    valid_turn = contiguous(valid, 2)
    turn[~valid_turn] = np.nan
    turn_logged[~valid_turn | ~contiguous(np.isfinite(logged), 2)] = np.nan
    data = np.column_stack([x, y, np.cos(h), np.sin(h), turn, turn_logged, valid])
    receipt.update(
        status="usable" if valid.any() else "no_eligible_samples",
        leg_seconds=(end - start) * 0.2,
        eligible_samples=int(valid.sum()),
    )
    return ((start, data) if valid.any() else None), receipt


def lag_measure(a, b, common):
    mask = contiguous(common & np.isfinite(a) & np.isfinite(b), 5)
    times = np.flatnonzero(mask)
    if len(times) < 100:
        return None
    lags = np.arange(-5, 6)

    def corr_at(anchor, other, offsets):
        first = anchor[times] - anchor[times].mean()
        second = other[times[:, None] + offsets]
        centered = second - second.mean(axis=0)
        norm = np.linalg.norm(first) * np.linalg.norm(centered, axis=0)
        if np.any(norm < 1e-12):
            return None
        return (first @ centered) / norm

    forward = corr_at(a, b, lags)
    reverse = corr_at(b, a, -lags)
    if forward is None or reverse is None:
        return None
    corr = (forward + reverse) / 2
    high = np.max(corr)
    winners = lags[np.isclose(corr, high, rtol=0, atol=1e-10)]
    lag = (
        int(winners[0])
        if len(winners) == 1
        else (
            int(winners[np.argmin(abs(winners))])
            if np.all(winners > 0) or np.all(winners < 0)
            else 0
        )
    )
    return dict(
        ticks=len(times), lag_ticks=lag, peak=float(high), corr_zero=float(corr[5])
    )


def summarize_pair(a, b, held):
    start = max(a[0], b[0])
    end = min(a[0] + len(a[1]), b[0] + len(b[1]))
    if end - start < 100:
        return []
    ax, ay, ac, as_, angle_a, logged_a, av = a[1][start - a[0] : end - a[0]].T
    bx, by, bc, bs, angle_b, logged_b, bv = b[1][start - b[0] : end - b[0]].T
    gap = np.hypot(ax - bx, ay - by)
    # Magnitude normalization is unnecessary for the sign of the projection.
    meanx, meany = ac + bc, as_ + bs
    valid = av.astype(bool) & bv.astype(bool) & (np.hypot(meanx, meany) > 1e-6)
    projection = (ax - bx) * meanx + (ay - by) * meany
    result = []
    for distance in (25, 50, 100):
        close = valid & (gap <= distance)
        if close.sum() < 100:
            continue
        p = projection[close]
        front = float(((p > 0).sum() + 0.5 * (p == 0).sum()) / len(p))
        row = {
            "distance_m": distance,
            "paired_samples": len(p),
            "a_front_fraction": front,
        }
        if held:
            for name, ta, tb in (
                ("positions", angle_a, angle_b),
                ("logger", logged_a, logged_b),
            ):
                lag = lag_measure(ta, tb, close)
                if lag:
                    row.update({name + "_" + k: v for k, v in lag.items()})
        result.append(row)
    return result


def main(archive, out):
    with archive.open("rb") as file:
        if file_digest(file, "sha256").hexdigest() != SHA256:
            raise ValueError("Source archive SHA-256 mismatch")
    tracks = defaultdict(dict)
    receipts = []
    pairs = []
    with ZipFile(archive) as z:
        for member in z.namelist():
            m = TRACK.fullmatch(member)
            if m and int(m[3]) <= 8:
                flock, bird, release = int(m[1]), m[2], int(m[3])
                tracks[flock, release][bird] = member
        for (flock, release), members in sorted(tracks.items()):
            parsed = {}
            for bird, member in sorted(members.items()):
                with z.open(member) as file:
                    tr, receipt = prepare(file)
                receipts.append(
                    dict(flock=flock, release=release, bird=bird, **receipt)
                )
                if tr is not None:
                    parsed[bird] = tr
            for a, b in combinations(sorted(parsed), 2):
                for values in summarize_pair(parsed[a], parsed[b], release >= 7):
                    pairs.append(
                        dict(flock=flock, release=release, bird_a=a, bird_b=b, **values)
                    )
    out.mkdir(parents=True, exist_ok=True)
    pd.DataFrame(receipts).to_csv(out / "track-audit.csv", index=False)
    pd.DataFrame(pairs).to_csv(out / "pair-measures.csv", index=False)
    receipt = {
        "raw_track_files": len(receipts),
        "source_rows": sum(x["rows"] for x in receipts),
        "usable_tracks": sum(x["status"] == "usable" for x in receipts),
        "pair_distance_rows": len(pairs),
    }
    (out / "source-audit.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    main(args.archive, args.out)
