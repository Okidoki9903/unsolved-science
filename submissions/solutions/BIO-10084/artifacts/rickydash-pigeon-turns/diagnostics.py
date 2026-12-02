"""Exploratory checks of front-position stability and the signal used to estimate delay."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

from flights import TRACK, contiguous, prepare
from score import evaluate


def heading_alignment(track_a, track_b):
    start = max(track_a[0], track_b[0])
    end = min(track_a[0] + len(track_a[1]), track_b[0] + len(track_b[1]))
    if end - start < 100:
        return None
    a = track_a[1][start - track_a[0] : end - track_a[0]]
    b = track_b[1][start - track_b[0] : end - track_b[0]]
    a_dir, b_dir = a[:, 2:4], b[:, 2:4]
    valid_pair = a[:, 6].astype(bool) & b[:, 6].astype(bool)
    valid_pair &= np.linalg.norm(a_dir + b_dir, axis=1) > 1e-6
    valid_pair &= np.linalg.norm(a[:, :2] - b[:, :2], axis=1) <= 50
    # Reuse the exact central times eligible for the position-derived turn signal.
    valid_pair &= np.isfinite(a[:, 4]) & np.isfinite(b[:, 4])
    times = np.flatnonzero(contiguous(valid_pair, 5))
    if len(times) < 100:
        return None
    lags = np.arange(-5, 6)
    alignment = []
    for k in lags:
        forward = np.sum(a_dir[times] * b_dir[times + k], axis=1)
        reverse = np.sum(b_dir[times] * a_dir[times - k], axis=1)
        alignment.append((forward.mean() + reverse.mean()) / 2)
    high = max(alignment)
    tied = lags[np.isclose(alignment, high, atol=1e-10, rtol=0)]
    lag = min(tied, key=abs) if np.all(tied > 0) or np.all(tied < 0) else 0
    return dict(
        heading_ticks=len(times),
        heading_lag_ticks=int(lag),
        heading_peak=float(high),
        heading_corr_zero=float(alignment[5]),
    )


def main(archive, folder):
    base = pd.read_csv(folder / "pair-measures.csv")
    keys = ["flock", "release", "bird_a", "bird_b"]
    groups = defaultdict(dict)
    rows = []
    with ZipFile(archive) as z:
        for member in z.namelist():
            m = TRACK.fullmatch(member)
            if m and int(m[3]) in (7, 8):
                groups[int(m[1]), int(m[3])][m[2]] = member
        for (flock, flight), members in sorted(groups.items()):
            usable = {}
            for bird, member in sorted(members.items()):
                with z.open(member) as fd:
                    track, _ = prepare(fd)
                if track is not None:
                    usable[bird] = track
            for a, b in combinations(sorted(usable), 2):
                angles = heading_alignment(usable[a], usable[b])
                if angles is not None:
                    rows.append(
                        dict(flock=flock, release=flight, bird_a=a, bird_b=b, **angles)
                    )
    pairs = base[base.distance_m == 50].merge(
        pd.DataFrame(rows), how="left", on=keys, validate="one_to_one"
    )
    measured = pairs.positions_lag_ticks.notna()
    assert np.array_equal(pairs.heading_ticks.notna(), measured)
    assert np.array_equal(
        pairs.loc[measured, "heading_ticks"], pairs.loc[measured, "positions_ticks"]
    )
    # Encode orientation with the same sign convention as the score routine.
    pairs["geometry_lag_ticks"] = np.sign(pairs.a_front_fraction - 0.5).where(measured)
    pairs["geometry_peak"] = abs(2 * pairs.a_front_fraction - 1).where(measured)
    pairs["geometry_ticks"] = pairs.paired_samples.where(measured)
    tables = {}
    summaries = {}
    for signal in ("heading", "geometry"):
        table, result = evaluate(pairs, 50, signal)
        tables[signal] = table
        summaries[signal] = {
            k: result[k]
            for k in (
                "flocks",
                "flights",
                "measured_pair_flights",
                "eligible_prior_pair_flights",
                "equal_flock_score",
                "descriptive_flock_bootstrap_95",
                "null_tail_p",
                "null_draws",
                "per_flock",
            )
        }
        if signal == "heading":
            summaries[signal].update(
                zero_or_tied_lags=result["zero_or_tied_lags"],
                median_peak_alignment=result["median_peak_correlation"],
                median_absolute_lag_seconds=result["median_absolute_lag_seconds"],
            )
        else:
            for cluster in summaries[signal]["per_flock"]:
                cluster.pop("contemporaneous_credit")
                cluster["resolved_orientation_pair_flights"] = cluster.pop(
                    "resolved_pair_flights"
                )
    matched = tables["heading"][
        keys + ["timing_sign", "lag_seconds", "peak_correlation", "credit"]
    ].rename(
        columns={
            "timing_sign": "heading_delay_sign",
            "lag_seconds": "heading_lag_seconds",
            "peak_correlation": "heading_peak_alignment",
            "credit": "heading_credit",
        }
    )
    matched = matched.merge(
        tables["geometry"][
            keys + ["a_front_fraction", "early_a", "early_b", "credit"]
        ].rename(columns={"credit": "front_position_credit"}),
        on=keys,
        validate="one_to_one",
    )
    subset = pairs.loc[
        measured, keys + ["positions_lag_ticks", "positions_peak", "heading_corr_zero"]
    ]
    matched = matched.merge(subset, on=keys, validate="one_to_one")
    signs = np.sign(matched.positions_lag_ticks)
    summaries["comparison"] = dict(
        eligible_pairs=len(matched),
        same_sign_including_zero=int((signs == matched.heading_delay_sign).sum()),
        both_resolved=int(((signs != 0) & (matched.heading_delay_sign != 0)).sum()),
        opposite_nonzero=int((signs * matched.heading_delay_sign < 0).sum()),
        position_turn_only_resolved=int(
            ((signs != 0) & (matched.heading_delay_sign == 0)).sum()
        ),
        heading_only_resolved=int(
            ((signs == 0) & (matched.heading_delay_sign != 0)).sum()
        ),
        median_heading_gain_over_zero_lag=float(
            (matched.heading_peak_alignment - matched.heading_corr_zero).median()
        ),
    )
    matched.to_csv(folder / "diagnostic-pairs.csv", index=False)
    (folder / "diagnostics.json").write_text(
        json.dumps(summaries, indent=2, allow_nan=False) + "\n"
    )
    print(
        json.dumps(
            {
                key: {k: v for k, v in row.items() if k != "per_flock"}
                for key, row in summaries.items()
            }
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    main(args.archive, args.folder)
