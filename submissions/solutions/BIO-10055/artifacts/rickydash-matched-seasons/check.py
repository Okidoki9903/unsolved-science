"""Independently audit date choice and seasonal recurrence using taxon incidence vectors."""

import argparse
from collections import Counter, defaultdict
from datetime import date
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path

import numpy as np
import pandas as pd
from scipy.spatial.distance import braycurtis


ARCHIVES = {
    "madison": "cdb7cc8c3f270a1fbe343fc131e688ca1bf7ca4431615f9e5dde02897c4315fd",
    "zurich": "3efc26a2fea48de76350d6a7d33d772358807f14249b38ae9982afd0426eecf2",
}


def schedule(frame, label):
    years = pd.DatetimeIndex(frame.index).year
    first, second = ((5, 15), (9, 1)) if label == "wider_seasons" else ((6, 1), (8, 15))
    result = {}
    for year in sorted(set(years)):
        if year % 2 != (0 if label == "even_first_year" else 1):
            continue
        selected = []
        for y in (year, year + 1):
            timestamps = list(frame.index[years == y])
            for month, day in (first, second):
                target = date(y, month, day).toordinal()
                eligible = sorted(
                    (abs(t.toordinal() - target), t)
                    for t in timestamps
                    if abs(t.toordinal() - target) <= 21
                )
                if eligible:
                    selected.append(eligible[0][1])
        if len(selected) == 4:
            result[year] = selected
    return result


def exact_tail(contrasts):
    by_lake = Counter(k[0] for k in contrasts)
    calendar = defaultdict(Fraction)
    for (lake, y), v in contrasts.items():
        calendar[y] += Fraction(round(2 * v), 2 * len(by_lake) * by_lake[lake])
    observed = sum(calendar.values())
    # A subset of flipped blocks has statistic observed minus twice its sum.
    partial = Counter({Fraction(0): 1})
    for val in calendar.values():
        updated = partial.copy()
        for current, n in partial.items():
            updated[current + val] += n
        partial = updated
    assert sum(partial.values()) == 2 ** len(calendar)
    extreme = sum(
        n
        for changed, n in partial.items()
        if abs(observed - 2 * changed) >= abs(observed)
    )
    return float(observed), extreme / 2 ** len(calendar)


def verify(cache, folder):
    ref = json.loads((folder / "results.json").read_text())
    exports = pd.read_csv(folder / "blocks.csv")
    receipt = {}
    for name, digest in ARCHIVES.items():
        path = cache / (name + "-biotime.csv")
        assert sha256(path.read_bytes()).hexdigest() == digest
        raw = pd.read_csv(path)
        raw = raw.loc[raw.BIOMAS.gt(0) & raw.valid_name.notna()].copy()
        raw["date"] = pd.to_datetime(
            raw[["YEAR", "MONTH", "DAY"]].rename(columns=str.lower)
        )
        raw["lake"] = (
            raw.SAMPLE_DESC.str.extract(r"^([A-Z]{2})_", expand=False)
            if name == "madison"
            else "Zurich"
        )
        raw["genus"] = raw.valid_name.str.split().str[0]
        n = members = 0
        for design, target in ref[name]["designs"].items():
            by_lake = {}
            for lake, group in raw.groupby("lake"):
                key = "valid_name" if design == "reported_names" else "genus"
                # A duplicate (visit, label) contributes biomass once per original row.
                frame = group.pivot_table(
                    index="date",
                    columns=key,
                    values="BIOMAS",
                    aggfunc="sum",
                    fill_value=0,
                )
                by_lake[lake] = frame.div(frame.sum(axis=1), axis="index")
            expected = exports[
                (exports.study == name) & (exports.design == design)
            ].set_index(["lake", "first_year"])
            seen = {}
            brays = defaultdict(list)
            days = []
            for lake, matrix in by_lake.items():
                for year, stamps in schedule(matrix, design).items():
                    row = expected.loc[(lake, year)]
                    assert [s.date().isoformat() for s in stamps] == [
                        row[k] for k in ("date_a", "date_b", "date_c", "date_d")
                    ]
                    vals = matrix.loc[stamps].to_numpy()
                    vec = (
                        vals >= 0.01 if design == "one_percent_biovolume" else vals > 0
                    ).astype(int)
                    a, b, c, d = vec
                    # Each presence pattern contributes -1, 0, or +1. Rows
                    # with no within-year seasonal difference contribute zero.
                    recurrence = (a - b) * (c - d)
                    agree = np.count_nonzero(recurrence == 1)
                    reverse = np.count_nonzero(recurrence == -1)
                    assert (
                        row.same_phase_exclusive == agree
                        and row.reversed_phase_exclusive == reverse
                    )
                    value = float(recurrence.sum() / 2)
                    assert value == row.union_difference
                    similar = (np.minimum(a, c).sum() + np.minimum(b, d).sum()) / 2
                    other = (np.minimum(a, d).sum() + np.minimum(b, c).sum()) / 2
                    assert (
                        similar == row.matched_intersection
                        and other == row.crossed_intersection
                    )
                    mean_single = vec.sum(axis=1).mean()
                    assert mean_single == row.mean_single_richness
                    assert (
                        2 * mean_single - similar == row.matched_union
                        and 2 * mean_single - other == row.crossed_union
                    )
                    v, w, x, y = vals
                    matching = (braycurtis(v, x) + braycurtis(w, y)) / 2
                    crossed = (braycurtis(v, y) + braycurtis(w, x)) / 2
                    assert np.allclose(
                        [matching, crossed],
                        [row.matched_bray, row.crossed_bray],
                        atol=1e-12,
                        rtol=0,
                    )
                    separations = [
                        (stamps[j] - stamps[i]).days
                        for i, j in ((0, 2), (1, 3), (0, 3), (1, 2))
                    ]
                    assert sum(separations[:2]) == sum(separations[2:])
                    assert (
                        sum(separations[:2]) / 2
                        == row.matched_mean_days
                        == row.crossed_mean_days
                    )
                    seen[lake, year] = value
                    brays[lake].append(crossed - matching)
                    days.extend((lake, t) for t in stamps)
                    members += len(recurrence)
            assert set(seen) == set(expected.index) and len(days) == len(set(days))
            mean_delta, p = exact_tail(seen)
            assert math.isclose(mean_delta, target["union_difference"], abs_tol=1e-12)
            assert p == target["union_exact_two_sided_sign_swap_p"]
            assert math.isclose(
                np.mean([np.mean(v) for v in brays.values()]),
                target["bray_difference"],
                abs_tol=1e-12,
            )
            n += len(seen)
        receipt[name] = dict(
            original_positive_rows=len(raw),
            excluded_rows=ref[name]["source"]["rows"] - len(raw),
            design_block_rows_reconstructed=n,
            individual_taxon_block_patterns_checked=members,
            exact_signed_null_distributions_checked=len(ref[name]["designs"]),
        )
    (folder / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    verify(args.cache, args.folder)
