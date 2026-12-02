"""Test whether front position on releases 1–6 predicts relative turn timing on 7–8."""

import argparse
from itertools import permutations
import json
from pathlib import Path

import numpy as np
import pandas as pd


def earlier_front(pairs):
    training = pairs[pairs.release <= 6]
    a = training[["flock", "release", "bird_a", "a_front_fraction"]].copy()
    a.columns = ["flock", "release", "bird", "front"]
    b = training[["flock", "release", "bird_b", "a_front_fraction"]].copy()
    b.columns = a.columns
    b["front"] = 1 - b.front
    sides = pd.concat([a, b])
    per_flight = sides.groupby(["flock", "release", "bird"]).front.agg(
        ["count", "mean"]
    )
    per_flight = per_flight[per_flight["count"] >= 2]
    scores = per_flight.groupby(["flock", "bird"])["mean"].agg(["count", "mean"])
    return scores[scores["count"] >= 3]["mean"]


def evaluate(measures, distance, signal):
    pairs = measures[measures.distance_m == distance]
    ranks = earlier_front(pairs)
    delay = signal + "_lag_ticks"
    tests = pairs[(pairs.release >= 7) & pairs[delay].notna()].copy()
    tests["early_a"] = [
        ranks.get((r.flock, r.bird_a), np.nan) for r in tests.itertuples()
    ]
    tests["early_b"] = [
        ranks.get((r.flock, r.bird_b), np.nan) for r in tests.itertuples()
    ]
    test = tests.dropna(subset=["early_a", "early_b"]).copy()
    test["timing_sign"] = np.sign(test[delay]).astype(int)
    test["prior_sign"] = np.sign(test.early_a - test.early_b)
    test["present_sign"] = np.sign(test.a_front_fraction - 0.5)
    test["credit"] = (1 + test.timing_sign * test.prior_sign) / 2
    test["present_credit"] = (1 + test.timing_sign * test.present_sign) / 2
    test["peak_correlation"] = test[signal + "_peak"]
    test["lag_seconds"] = test[delay] * 0.2
    test["central_timestamps"] = test[signal + "_ticks"].astype(int)
    cols = [
        "flock",
        "release",
        "bird_a",
        "bird_b",
        "central_timestamps",
        "timing_sign",
        "lag_seconds",
        "peak_correlation",
        "early_a",
        "early_b",
        "prior_sign",
        "a_front_fraction",
        "credit",
        "present_credit",
    ]
    within = []
    permutation_distributions = []
    for flock, frame in test.groupby("flock"):
        rank = ranks.loc[flock].sort_index()
        a = rank.index.get_indexer(frame.bird_a)
        b = rank.index.get_indexer(frame.bird_b)
        signs = frame.timing_sign.to_numpy()

        def flock_mean(credit):
            return float(
                np.mean(
                    [
                        np.mean(credit[frame.release.to_numpy() == flight])
                        for flight in sorted(frame.release.unique())
                    ]
                )
            )

        mean = flock_mean(frame.credit.to_numpy())
        null = []
        for perm in permutations(rank.to_numpy()):
            assigned = np.asarray(perm)
            null.append(
                flock_mean((1 + signs * np.sign(assigned[a] - assigned[b])) / 2)
            )
        np.testing.assert_allclose(np.mean(null), 0.5, atol=1e-12)
        resolved = frame[(frame.timing_sign != 0) & (frame.prior_sign != 0)]
        only_resolved = (
            float(resolved.groupby("release").credit.mean().mean())
            if len(resolved)
            else None
        )
        within.append(
            dict(
                flock=int(flock),
                flights=int(frame.release.nunique()),
                pair_flights=len(frame),
                eligible_prior_birds=len(rank),
                resolved_pair_flights=len(resolved),
                credit=mean,
                resolved_credit=only_resolved,
                contemporaneous_credit=flock_mean(frame.present_credit.to_numpy()),
                within_flock_permutations=len(null),
            )
        )
        permutation_distributions.append(np.array(null))
    means = np.array([x["credit"] for x in within])
    obs = means.mean()
    rng = np.random.default_rng(10084)
    summed_null = sum(
        rng.choice(null, 50000) for null in permutation_distributions
    ) / len(within)
    p = (1 + np.count_nonzero(summed_null >= obs - 1e-12)) / (len(summed_null) + 1)
    rng = np.random.default_rng(10084)
    ci = np.quantile(
        rng.choice(means, size=(20000, len(means))).mean(axis=1), [0.025, 0.975]
    )
    resolved_scores = [
        x["resolved_credit"] for x in within if x["resolved_credit"] is not None
    ]
    summary = dict(
        distance_m=distance,
        signal=signal,
        flocks=len(means),
        flights=len(test[["flock", "release"]].drop_duplicates()),
        measured_pair_flights=len(tests),
        eligible_prior_pair_flights=len(test),
        zero_or_tied_lags=int((test.timing_sign == 0).sum()),
        resolved_pair_flights=sum(x["resolved_pair_flights"] for x in within),
        equal_flock_score=float(obs),
        descriptive_flock_bootstrap_95=ci.tolist(),
        null_tail_p=float(p),
        null_draws=len(summed_null),
        resolved_only_equal_flock_score=float(np.mean(resolved_scores))
        if resolved_scores
        else None,
        contemporary_equal_flock_score=float(
            np.mean([x["contemporaneous_credit"] for x in within])
        ),
        median_peak_correlation=float(test.peak_correlation.median()),
        median_absolute_lag_seconds=float(test.lag_seconds.abs().median()),
        per_flock=within,
    )
    return test[cols], summary


def main(folder):
    source = pd.read_csv(folder / "pair-measures.csv")
    summaries = {}
    tables = []
    for signal in ("positions", "logger"):
        for distance in (25, 50, 100):
            table, score = evaluate(source, distance, signal)
            table = table.assign(signal=signal, distance_m=distance)
            tables.append(table)
            summaries[f"{signal}_{distance}"] = score
    pd.concat(tables).to_csv(folder / "held-out-pairs.csv", index=False)
    (folder / "results.json").write_text(
        json.dumps(summaries, indent=2, allow_nan=False) + "\n"
    )
    print(
        json.dumps(
            {
                k: {
                    s: v[s]
                    for s in (
                        "equal_flock_score",
                        "eligible_prior_pair_flights",
                        "zero_or_tied_lags",
                        "null_tail_p",
                        "descriptive_flock_bootstrap_95",
                    )
                }
                for k, v in summaries.items()
            }
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    main(p.parse_args().folder)
