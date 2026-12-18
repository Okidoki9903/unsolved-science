"""Reanalyze repeated public body-temperature observations under matched visit conditions."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import Request, urlopen

import numpy as np
import pandas as pd


DATA_URL = "https://osf.io/download/uakf5/"
DATA_SHA256 = "711fcbb5d5726fdf80d69fc3f96e42d9321da0cdb26240e027684ca56ceb71ef"
YEAR = 365.2425


def source(path):
    if not path.exists():
        with urlopen(
            Request(DATA_URL, headers={"User-Agent": "Temperature-reanalysis/1.0"}),
            timeout=40,
        ) as fd:
            raw = fd.read()
        if sha256(raw).hexdigest() != DATA_SHA256:
            raise ValueError("Downloaded data differ from original")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    if sha256(path.read_bytes()).hexdigest() != DATA_SHA256:
        raise ValueError("Original study checksum mismatch")
    columns = [
        "subject_id",
        "doctor_id",
        "date",
        "age",
        "temp",
        "season_bin",
        "method_bin",
        "ambient_temp",
    ]
    f = pd.read_csv(path, usecols=columns)
    assert f.notna().all().all()
    f["date"] = pd.to_datetime(f.date, format="%Y/%m/%d")
    f["month"] = f.date.dt.month
    f["day"] = (f.date - pd.Timestamp("2000-01-01")).dt.days
    return f


def choose(f, fields, min_days=365):
    group = f.groupby(["subject_id", *fields], sort=False)
    ends = group.day.agg(["idxmin", "idxmax"])
    first = f.loc[ends["idxmin"]].reset_index(drop=True)
    last = f.loc[ends["idxmax"]].reset_index(drop=True)
    assert (first.subject_id.to_numpy() == last.subject_id.to_numpy()).all()
    pairs = pd.DataFrame(
        dict(
            subject=first.subject_id,
            doctor=first.doctor_id,
            doctor_last=last.doctor_id,
            method=first.method_bin,
            method_last=last.method_bin,
            start=first.day,
            end=last.day,
            days=last.day - first.day,
            temp_start=first.temp,
            temp_end=last.temp,
            ambient_change=last.ambient_temp - first.ambient_temp,
        )
    )
    pairs = pairs[pairs.days >= min_days].sort_values(
        ["subject", "days", "start", "end"], ascending=[True, False, True, True]
    )
    return pairs.drop_duplicates("subject").copy()


def ratio_ci(num, den, seed):
    if len(num) < 2:
        return None
    rng = np.random.default_rng(seed)
    estimates = []
    for _ in range(40):
        idx = rng.integers(0, len(num), size=(500, len(num)))
        estimates.extend(10 * num[idx].sum(axis=1) / den[idx].sum(axis=1))
    return np.quantile(estimates, [0.025, 0.975]).tolist()


def summarize(pairs):
    if pairs.empty:
        return {"participants": 0}
    h = pairs.days.to_numpy() / YEAR
    d = (pairs.temp_end - pairs.temp_start).to_numpy()
    ambient = pairs.ambient_change.to_numpy()
    numer = h * d
    den = h * h
    pooled = 10 * numer.sum() / den.sum()
    individual = 10 * d / h
    matched_doctors = bool((pairs.doctor == pairs.doctor_last).all())
    by = (
        pd.DataFrame(dict(doctor=pairs.doctor, n=numer, w=den, count=1))
        .groupby("doctor", sort=True)[["n", "w", "count"]]
        .sum()
    )
    concentration = None
    if matched_doctors:
        largest = by.loc[by.w.idxmax()]
        remaining = by.drop(by.w.idxmax())
        concentration = dict(
            largest_elapsed_squared_weight_fraction=float(largest.w / den.sum()),
            people_in_largest_weight_group=int(largest["count"]),
            largest_participant_fraction=float(by["count"].max() / len(pairs)),
            slope_excluding_largest_weight_observer=float(
                10 * remaining.n.sum() / remaining.w.sum()
            )
            if len(remaining)
            else None,
        )
    if matched_doctors and len(by) > 1:
        n = by.n.to_numpy()
        w = by.w.to_numpy()
        loo = 10 * (sum(n) - n) / (sum(w) - w)
        doctor_ci = ratio_ci(n, w, 10036)
        leave_one = [float(loo.min()), float(loo.max())]
    else:
        doctor_ci = leave_one = None
    design = np.column_stack([h, ambient])
    adj = (
        np.linalg.lstsq(design, d, rcond=None)[0]
        if np.linalg.matrix_rank(design) == 2
        else None
    )
    return dict(
        participants=len(pairs),
        matched_doctors=len(by) if matched_doctors else None,
        observer_concentration=concentration,
        same_doctor_pairs=int((pairs.doctor == pairs.doctor_last).sum()),
        tympanic_pairs=int(((pairs.method == 0) & (pairs.method_last == 0)).sum()),
        oral_pairs=int(((pairs.method == 1) & (pairs.method_last == 1)).sum()),
        mean_first_c=float(pairs.temp_start.mean()),
        mean_last_c=float(pairs.temp_end.mean()),
        mean_change_c=float(d.mean()),
        span_years_quartiles=np.quantile(h, [0.25, 0.5, 0.75]).tolist(),
        first_to_last_calendar_year=[
            int(
                (
                    pd.Timestamp("2000-01-01")
                    + pd.Timedelta(days=int(pairs.start.min()))
                ).year
            ),
            int(
                (
                    pd.Timestamp("2000-01-01") + pd.Timedelta(days=int(pairs.end.max()))
                ).year
            ),
        ],
        interval_weighted_slope_c_per_decade=float(pooled),
        equal_person_slope_c_per_decade=float(individual.mean()),
        median_person_slope_c_per_decade=float(np.median(individual)),
        interval_weighted_slope_doctor_bootstrap_95=doctor_ci,
        interval_weighted_slope_person_bootstrap_95=ratio_ci(numer, den, 10036),
        leave_one_doctor_out_slope_range=leave_one,
        ambient_adjusted_slope_c_per_decade=float(10 * adj[0])
        if adj is not None
        else None,
        ambient_difference_coefficient=float(adj[1]) if adj is not None else None,
        elapsed_squared_years_sum=float(den.sum()),
        elapsed_years_times_temp_change_sum=float(numer.sum()),
    )


def main(path, output):
    f = source(path)
    repeated = f.duplicated(["subject_id", "date"], keep=False)
    eligible = f[~repeated]
    primary_fields = ["doctor_id", "method_bin", "season_bin"]
    primary = choose(eligible, primary_fields)
    sets = dict(
        primary=primary,
        allow_different_observers=choose(eligible, ["method_bin", "season_bin"]),
        same_five_year_age_band=choose(eligible, [*primary_fields, "age"]),
        same_calendar_month=choose(eligible, ["doctor_id", "method_bin", "month"]),
        minimum_two_years=choose(eligible, primary_fields, 731),
        primary_tympanic=primary[primary.method == 0],
        primary_oral=primary[primary.method == 1],
    )
    summaries = {k: summarize(p) for k, p in sets.items()}
    years = (f.day - f.day.mean()).to_numpy() / YEAR
    pooled = {}
    for method in (False, True):
        X = np.column_stack(
            [np.ones(len(f)), years] + ([f.method_bin.to_numpy()] if method else [])
        )
        coef = np.linalg.lstsq(X, f.temp.to_numpy(), rcond=None)[0]
        pooled["linear_trend_plus_method" if method else "linear_trend"] = dict(
            slope_c_per_decade=float(10 * coef[1]),
            oral_indicator_c=float(coef[2]) if method else None,
        )
    method_ranges = {}
    for m, group in f.groupby("method_bin"):
        method_ranges["tympanic" if m == 0 else "oral"] = dict(
            visit_count=len(group),
            earliest=str(group.date.min().date()),
            latest=str(group.date.max().date()),
            people=group.subject_id.nunique(),
            observers=group.doctor_id.nunique(),
        )
    results = dict(
        original_source_sha256=DATA_SHA256,
        visits=len(f),
        participants=f.subject_id.nunique(),
        observers=f.doctor_id.nunique(),
        duplicate_patient_date_rows_excluded=int(repeated.sum()),
        eligible_visits=len(eligible),
        dates_with_both_methods=int(
            (f.groupby("date").method_bin.nunique() == 2).sum()
        ),
        year_months_with_both_methods=int(
            (f.groupby(f.date.dt.to_period("M")).method_bin.nunique() == 2).sum()
        ),
        subjects_observed_by_both_methods=int(
            (f.groupby("subject_id").method_bin.nunique() == 2).sum()
        ),
        original_method_coverage=method_ranges,
        all_visits=pooled,
        paired=summaries,
    )
    output.mkdir(parents=True, exist_ok=True)
    (output / "results.json").write_text(
        json.dumps(results, indent=2, allow_nan=False) + "\n"
    )
    for k, r in summaries.items():
        print(
            k,
            r["participants"],
            r.get("matched_doctors"),
            r.get("interval_weighted_slope_c_per_decade"),
            r.get("interval_weighted_slope_doctor_bootstrap_95"),
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    main(args.source, args.output)
