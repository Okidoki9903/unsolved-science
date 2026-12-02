"""Bounds on paired glucose monitor disagreement under within-day retiming."""

import argparse
import csv
from collections import Counter
from datetime import datetime
import io
import json
from pathlib import Path
import re
from zipfile import ZipFile

import numpy as np
from fetch import SHA, digest

EPS = 1e-5
METRICS = (
    "synchronous_mad",
    "sorting_floor",
    "threshold_low_mismatch",
    "threshold_low_floor",
    "threshold_high_mismatch",
    "threshold_high_floor",
)
SEED = 20261202


def glucose(s):
    if s.strip().lower() in ("", "na", "nan", "n/a"):
        return np.nan
    return float(s)


def glucose_rows(z, name):
    by_time = {}
    seen = set()
    stats = Counter()
    previous = None
    with z.open(name) as f:
        for row in csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig")):
            time = datetime.fromisoformat(row["Timestamp"])
            if time.second or time.microsecond:
                raise ValueError("Time off minute grid")
            tick = time.toordinal() * 1440 + time.hour * 60 + time.minute
            if previous is not None and tick < previous:
                stats["unsorted_time_steps"] += 1
            previous = tick
            value = (glucose(row["Libre GL"]), glucose(row["Dexcom GL"]))
            stats["source_rows"] += 1
            if tick in seen:
                continue
            if tick in by_time:
                if np.array_equal(value, by_time[tick], equal_nan=True):
                    stats["identical_duplicates"] += 1
                else:
                    stats["conflicting_minutes"] += 1
                    del by_time[tick]
                    seen.add(tick)
            else:
                by_time[tick] = value
    ticks = np.array(sorted(by_time), dtype=np.int64)
    values = np.array([by_time[t] for t in ticks], dtype=float)
    for i, key in enumerate(("libre", "dexcom")):
        obs = values[:, i]
        stats[key + "_outside_nominal_range"] = int(
            np.sum(np.isfinite(obs) & ((obs < 40) | (obs > 400)))
        )
    # Preserve finite released readings, including any flagged out-of-nominal values.
    return ticks, values[:, 0], values[:, 1], stats


def visible_knots(tick, v):
    prev, cur, nxt = v[:-2], v[1:-1], v[2:]
    good = (tick[1:-1] - tick[:-2] == 1) & (tick[2:] - tick[1:-1] == 1)
    good &= np.isfinite(prev) & np.isfinite(cur) & np.isfinite(nxt)
    good &= abs(cur - np.round(cur)) < EPS
    good &= abs((nxt - cur) - (cur - prev)) > EPS
    return np.flatnonzero(good) + 1


def knot_pairs(tick, x, y):
    left = visible_knots(tick, x)
    right = visible_knots(tick, y)
    rt = tick[right]
    candidates = []
    for ix in left:
        lower = np.searchsorted(rt, tick[ix] - 2, side="left")
        upper = np.searchsorted(rt, tick[ix] + 2, side="right")
        for j in right[lower:upper]:
            if tick[ix] // 1440 == tick[j] // 1440:
                candidates.append((abs(tick[ix] - tick[j]), int(ix), int(j)))
    usedl = set()
    usedr = set()
    pairs = []
    for gap, i, j in sorted(candidates):
        if i in usedl or j in usedr:
            continue
        usedl.add(i)
        usedr.add(j)
        pairs.append((i, j))
    if not pairs:
        return tick[:0], x[:0], y[:0]
    il, ir = np.array(sorted(pairs)).T
    return tick[il], x[il], y[ir]


def metrics(x, y):
    raw = np.mean(abs(y - x))
    floor = np.mean(abs(np.sort(x) - np.sort(y)))
    if floor > raw + 1e-8:
        raise ArithmeticError("Sorting increased the cost")
    out = [raw, floor]
    for a, b in [(x < 70, y < 70), (x > 180, y > 180)]:
        out.extend([np.mean(a != b), abs(int(a.sum()) - int(b.sum())) / len(a)])
    return np.array(out)


def measure(t, x, y, min_points, phase=None):
    blocks = []
    for d in sorted(set(t // 1440)):
        day = t // 1440 == d
        if np.sum(day) < min_points:
            continue
        if phase is not None:
            day &= t % 15 == phase
        if not np.any(day):
            continue
        blocks.append((x[day], y[day]))
    if len(blocks) < 4:
        return None
    offset = float(np.median(blocks[0][1] - blocks[0][0]))
    measured = []
    corrected = []
    for a, b in blocks[1:]:
        measured.append(metrics(a, b))
        corrected.append(metrics(a + offset, b))
    return {
        "days": len(blocks) - 1,
        "pairs": sum(len(a) for a, b in blocks[1:]),
        "offset": offset,
        "raw": np.mean(measured, axis=0),
        "corrected": np.mean(corrected, axis=0),
    }


def population(records, bootstrap=True):
    if not records:
        return {"participants": 0}
    raw = np.stack([r["raw"] for r in records])
    corrected = np.stack([r["corrected"] for r in records])
    avg = raw.mean(axis=0)
    adj = corrected.mean(axis=0)
    out = {
        "participants": len(records),
        "evaluation_days": sum(r["days"] for r in records),
        "evaluation_pairs": sum(r["pairs"] for r in records),
        "raw": dict(zip(METRICS, avg)),
        "offset_corrected": dict(zip(METRICS, adj)),
        "floor_fraction_of_synchronous": float(avg[1] / avg[0]),
        "corrected_floor_fraction": float(adj[1] / adj[0]),
        "change_in_synchronous_after_offset": float(adj[0] - avg[0]),
        "offset_median": float(np.median([r["offset"] for r in records])),
    }
    if bootstrap:
        idx = np.random.default_rng(SEED).integers(
            0, len(records), size=(20000, len(records))
        )
        a = raw[idx].mean(axis=1)
        b = corrected[idx].mean(axis=1)
        out["floor_fraction_95"] = np.quantile(
            a[:, 1] / a[:, 0], [0.025, 0.975]
        ).tolist()
        out["change_in_synchronous_after_offset_95"] = np.quantile(
            b[:, 0] - a[:, 0], [0.025, 0.975]
        ).tolist()
    return out


def biomarkers(z):
    with z.open("CGMacros/bio.csv") as f:
        table = csv.DictReader(io.TextIOWrapper(f, encoding="utf-8-sig"))
        out = {}
        for row in table:
            a = float(row["A1c PDL (Lab)"])
            pid = int(float(row["subject"]))
            if pid in out:
                raise ValueError("Duplicate subject")
            out[pid] = (
                "under_5.7" if a < 5.7 else "5.7_to_6.4" if a <= 6.4 else "over_6.4"
            )
        return out


def analyze(source):
    assert digest(source) == SHA
    groups = {}
    native = {}
    phases = {i: [] for i in range(15)}
    stats = Counter()
    with ZipFile(source) as z:
        labels = biomarkers(z)
        pattern = r"CGMacros/CGMacros-(\d+)/CGMacros-\1\.csv"
        files = sorted(
            (int(m[1]), n) for n in z.namelist() if (m := re.fullmatch(pattern, n))
        )
        if len(files) != 45 or len(labels) != 45:
            raise ValueError("Unexpected cohort")
        for pid, name in files:
            t, x, y, counts = glucose_rows(z, name)
            stats.update(counts)
            valid = np.isfinite(x) & np.isfinite(y)
            tm, l, d = t[valid], x[valid], y[valid]
            m = measure(tm, l, d, 720)
            if m:
                groups[pid] = m
                for phase in phases:
                    v = measure(tm, l, d, 720, phase)
                    if not v:
                        raise ValueError("Original grid days missing a phase")
                    phases[phase].append(v)
            kt, kx, ky = knot_pairs(t, x, y)
            nm = measure(kt, kx, ky, 24)
            if nm:
                native[pid] = nm
    phase_results = {str(k): population(rs, False) for k, rs in phases.items()}
    return {
        "screened_participants": len(labels),
        "quality_counts": dict(stats),
        "main": population(list(groups.values())),
        "strata": {
            g: population([r for pid, r in groups.items() if labels[pid] == g], False)
            for g in sorted(set(labels.values()))
        },
        "minute_grid_phases": phase_results,
        "slope_change_pairs": population(list(native.values())),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    results = analyze(args.data)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    print(
        json.dumps(
            {k: results[k] for k in ["quality_counts", "main", "slope_change_pairs"]}
        )
    )
