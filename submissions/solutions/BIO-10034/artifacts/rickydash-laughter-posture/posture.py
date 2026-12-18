"""Compare four-component Manhattan and Euclidean distances in archived laughter MRI scores."""

import argparse
import itertools
import json
from pathlib import Path

import numpy as np
import pyreadr


TYPES = ["Spontaneous Laughter", "Volitional Laughter", "Vowel"]
COLUMNS = ["PC1", "PC2", "PC3", "PC4"]
LABELS = {"Real_Laugh": TYPES[0], "Fake_Laugh": TYPES[1], "Vowel": TYPES[2]}


def read_scores(root):
    df = pyreadr.read_r(
        str(root / "Shiny_laugh_dat_v3.RData"), use_objects=["Shiny_scores"]
    )["Shiny_scores"].reset_index(drop=True)
    expected = {
        "Speaker",
        "Run_type",
        "Vocalisation",
        "Run_numeber",
        "Segment_Number",
        "Frame_Position",
        *COLUMNS,
    }
    if not expected.issubset(df.columns) or df[list(expected)].isna().any().any():
        raise ValueError("Incomplete archived score table")
    if set(df.Run_type) != set(TYPES):
        raise ValueError("Run condition names changed")
    return df


def distances(x, centers):
    delta = x[:, None, :] - np.asarray(centers)[None, :, :]
    return {
        "L1": np.abs(delta).sum(axis=2),
        "L2": np.sqrt(np.square(delta).sum(axis=2)),
    }


def accuracy(ds, truth):
    # The two candidate laughter classes are in columns 0 and 1.
    own = ds[np.arange(len(truth)), truth]
    other = ds[np.arange(len(truth)), 1 - truth]
    return (own < other).astype(float) + 0.5 * (own == other)


def reference_comparison(src, df, calculated):
    src = pyreadr.read_r(str(src), use_objects=["distance_scores_melt"])[
        "distance_scores_melt"
    ].reset_index(drop=True)
    parts = [
        src.loc[src.Centroid.astype(str) == k].reset_index(drop=True) for k in LABELS
    ]
    columns = ["Speaker", "Run_type", "Vocalisation"]
    for part in parts[1:]:
        if not parts[0][columns].equals(part[columns]):
            raise ValueError("Archive pivot order changed")
    names = parts[0][columns].astype(str).copy()
    names["Run_type"] = names.Run_type.map(LABELS)
    names["Vocalisation"] = names.Vocalisation.replace(LABELS)
    table = np.stack([v.Distance.to_numpy() for v in parts], axis=1)
    n = 0
    max_error = 0.0
    groups = 0

    def lex(v):
        rounded = np.round(v, 8)
        return np.lexsort((rounded[:, 2], rounded[:, 1], rounded[:, 0]))

    for tag, sub in df.groupby(columns, observed=True):
        mask = np.all(names[columns].to_numpy() == np.asarray(tag, dtype=str), axis=1)
        old = table[mask]
        new = calculated[sub.index]
        if len(old) != len(new):
            raise ValueError("Published groups differ between the two archives")
        err = np.abs(old[lex(old)] - new[lex(new)])
        max_error = max(max_error, float(err.max()))
        n += err.size
        groups += 1
    if n != len(src) or max_error > 1e-7:
        raise ValueError(
            f"Archived distance triples disagree with L1: rows {n}, error {max_error:.6g}"
        )
    return {
        "distance_values": n,
        "speaker_vocalization_groups": groups,
        "max_absolute_L1_difference": max_error,
        "method": "Unordered within-group triples indexed by the same public speaker and vocalization labels.",
    }


def study(root):
    df = read_scores(root)
    all_dist = {k: np.full((len(df), 3), np.nan) for k in ("L1", "L2")}
    ratio = {k: [] for k in all_dist}
    run_ratio = {k: [] for k in all_dist}
    raw_accuracy = {k: [] for k in all_dist}
    heldout = {k: [] for k in all_dist}
    matched_reuse = {k: [] for k in all_dist}
    flips = 0
    n_laugh = 0
    n_pairs = 0
    pair_flips = []
    total_runs = 0
    for _, s in df.groupby("Speaker", observed=True, sort=True):
        x = s[COLUMNS].to_numpy()
        types = s.Run_type.astype(str).to_numpy()
        runs = s.Run_numeber.to_numpy()
        group = np.array([TYPES.index(t) for t in types])
        refs = [np.median(x[group == k], axis=0) for k in range(3)]
        metric = distances(x, refs)
        for name, ds in metric.items():
            all_dist[name][s.index] = ds
            bytype, byrun = [], []
            for k in (0, 1):
                inclass = group == k
                bytype.append(float(ds[inclass, 2].mean()))
                byrun.append(
                    float(
                        np.mean(
                            [
                                ds[inclass & (runs == run), 2].mean()
                                for run in np.unique(runs[inclass])
                            ]
                        )
                    )
                )
            ratio[name].append(bytype[0] / bytype[1])
            run_ratio[name].append(byrun[0] / byrun[1])
            ac = accuracy(ds[group < 2], group[group < 2])
            raw_accuracy[name].append(
                np.mean([ac[group[group < 2] == k].mean() for k in (0, 1)])
            )
        keep = group < 2
        old = np.sign(metric["L1"][keep, 0] - metric["L1"][keep, 1])
        new = np.sign(metric["L2"][keep, 0] - metric["L2"][keep, 1])
        flips += int(np.count_nonzero(old != new))
        n_laugh += int(keep.sum())
        s_runs = np.unique(runs[group == 0])
        v_runs = np.unique(runs[group == 1])
        if min(len(s_runs), len(v_runs)) < 2:
            raise ValueError("Insufficient source runs")
        total_runs += len(s_runs) + len(v_runs)
        paired = {k: [] for k in metric}
        reused = {k: [] for k in metric}
        flipped = []
        for a, b in itertools.product(s_runs, v_runs):
            test = ((group == 0) & (runs == a)) | ((group == 1) & (runs == b))
            centers = [np.median(x[(group == k) & ~test], axis=0) for k in (0, 1)]
            yy = group[test]
            dd = distances(x[test], centers)
            for name, vals in dd.items():
                correct = accuracy(vals, yy)
                paired[name].append(np.mean([correct[yy == k].mean() for k in (0, 1)]))
                full_correct = accuracy(metric[name][test], yy)
                reused[name].append(
                    np.mean([full_correct[yy == k].mean() for k in (0, 1)])
                )
            different = np.sign(dd["L1"][:, 0] - dd["L1"][:, 1]) != np.sign(
                dd["L2"][:, 0] - dd["L2"][:, 1]
            )
            flipped.append(np.mean([different[yy == k].mean() for k in (0, 1)]))
        n_pairs += len(flipped)
        pair_flips.append(float(np.mean(flipped)))
        for name, v in paired.items():
            heldout[name].append(float(np.mean(v)))
            matched_reuse[name].append(float(np.mean(reused[name])))
    source_check = reference_comparison(
        root / "published-distances.rda", df, all_dist["L1"]
    )
    source_check["max_L1_minus_L2"] = float(np.max(all_dist["L1"] - all_dist["L2"]))
    source_check["distance_values_differ_at_1e_8"] = int(
        np.count_nonzero(abs(all_dist["L1"] - all_dist["L2"]) > 1e-8)
    )

    def summarize_ratio(values):
        logs = np.log(values)
        n = len(logs)
        grouped = np.asarray(list(itertools.product(range(n), repeat=n)))
        draws = np.exp(logs[grouped].mean(axis=1))
        return {
            "geometric_mean": float(np.exp(logs.mean())),
            "speaker_range": [min(values), max(values)],
            "speakers_above_one": int((logs > 0).sum()),
            "whole_speaker_percentile95": np.percentile(draws, [2.5, 97.5]).tolist(),
            "enumerated_speaker_resamples": len(draws),
        }

    return {
        "speakers": df.Speaker.nunique(),
        "all_frames": len(df),
        "frames_by_condition": {t: int((df.Run_type == t).sum()) for t in TYPES},
        "laughter_runs": total_runs,
        "heldout_run_pairs": n_pairs,
        "source_metric_check": source_check,
        "distance_to_vowels": {k: summarize_ratio(v) for k, v in ratio.items()},
        "equal_run_distance_to_vowels": {
            k: summarize_ratio(v) for k, v in run_ratio.items()
        },
        "own_centers_balanced_accuracy": {
            k: float(np.mean(v)) for k, v in raw_accuracy.items()
        },
        "laughter_frames": n_laugh,
        "own_centers_changed_choices": flips,
        "heldout_run_balanced_accuracy": {
            k: float(np.mean(v)) for k, v in heldout.items()
        },
        "run_matched_reused_balanced_accuracy": {
            k: float(np.mean(v)) for k, v in matched_reuse.items()
        },
        "heldout_choice_change_rate": float(np.mean(pair_flips)),
        "heldout_speaker_accuracy_ranges": {
            k: [min(v), max(v)] for k, v in heldout.items()
        },
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "results.json").write_text(
        json.dumps(study(a.source), indent=2, allow_nan=False) + "\n"
    )
