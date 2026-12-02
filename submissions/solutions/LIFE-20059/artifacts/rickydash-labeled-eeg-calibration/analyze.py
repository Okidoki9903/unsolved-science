#!/usr/bin/env python3
"""Fixed T-to-E motor-imagery calibration comparison; no test-session fitting."""

from pathlib import Path
import argparse, json, csv, hashlib
import numpy as np

SUBJECTS = list(range(1, 10))
WINDOWS = ["imagery", "pre_cue"]
MODELS = [
    "transfer_only",
    "transfer_plus_48",
    "target_only_48",
    "full_target_T_reference",
]
CLASSES = np.array([1, 2, 3, 4])
SEED = 20059


def means(x, y):
    assert set(np.unique(y)) == set(CLASSES)
    return np.stack([x[y == c].mean(axis=0) for c in CLASSES])


def fit_all(training):
    """This interface accepts T sessions only; E is not passed here."""
    centroids = {}
    receipts = []
    for s in SUBJECTS:
        subject = training[s]
        assert len(subject["labels"]) == 288
        calibration = subject["run"] == 1
        assert calibration.sum() == 48
        assert np.array_equal(
            np.bincount(subject["labels"][calibration], minlength=5)[1:], [12] * 4
        )
        for window in WINDOWS:
            donor_means = [
                means(training[t][window], training[t]["labels"])
                for t in SUBJECTS
                if t != s
            ]
            source = np.mean(donor_means, axis=0)
            target48 = means(
                subject[window][calibration], subject["labels"][calibration]
            )
            targetfull = means(subject[window], subject["labels"])
            centers = [source, 0.5 * source + 0.5 * target48, target48, targetfull]
            for model, c in zip(MODELS, centers):
                centroids[f"A{s:02d}__{window}__{model}"] = c
        receipts.append(
            dict(
                subject=s,
                source_subjects=[t for t in SUBJECTS if t != s],
                source_sessions=["T"],
                source_trials=8 * 288,
                target_calibration_session="T",
                target_calibration_run=1,
                target_labels_spent=48,
                effective_labels=48,
                calibration_class_counts=[12] * 4,
                held_out_session="E",
                reference_target_labels=288,
            )
        )
    return centroids, receipts


def classify(x, center):
    distances = ((x[:, None, :] - center[None, :, :]) ** 2).sum(axis=2)
    return CLASSES[np.argmin(distances, axis=1)]


def metrics(y, p):
    conf = np.zeros((4, 4), dtype=int)
    for a, b in zip(y, p):
        conf[int(a) - 1, int(b) - 1] += 1
    n = int(conf.sum())
    acc = float(np.trace(conf) / n)
    counts = conf.sum(axis=1)
    assert (counts > 0).all()
    expected = float(conf.sum(axis=0) @ counts / n**2)
    return dict(
        n=n,
        accuracy=acc,
        balanced_accuracy=float(np.mean(np.diag(conf) / counts)),
        kappa=float((acc - expected) / (1 - expected)),
        class_counts=[int(x) for x in counts],
        confusion=conf.tolist(),
    )


def bootstrap_subjects(values):
    rng = np.random.default_rng(SEED)
    a = np.asarray(values, dtype=float)
    assert a.shape == (9,)
    draws = a[rng.integers(0, 9, size=(10000, 9))].mean(axis=1)
    return dict(
        mean=float(a.mean()),
        lower95=float(np.quantile(draws, 0.025)),
        upper95=float(np.quantile(draws, 0.975)),
        seed=SEED,
        replicates=10000,
        unit="whole participant",
        interpretation="Descriptive paired participant bootstrap; only nine volunteers and shared donor training limit population inference.",
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--features", type=Path, default=Path(__file__).parent / "features")
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "results")
    ap.add_argument(
        "--audit", type=Path, default=Path(__file__).with_name("data_audit.json")
    )
    a = ap.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    # Globally all E sessions are kept out of fitting, including donors' E sessions.
    training = {s: dict(np.load(a.features / f"A{s:02d}T.npz")) for s in SUBJECTS}
    centroids, receipts = fit_all(training)
    (a.out / "fit_receipts.json").write_text(json.dumps(receipts, indent=2) + "\n")
    np.savez_compressed(a.out / "fitted_centroids_LOCAL_ONLY.npz", **centroids)
    scores = []
    local_predictions = {}
    for s in SUBJECTS:
        held = dict(np.load(a.features / f"A{s:02d}E.npz"))
        y = held["labels"]
        assert len(y) == 288 and np.array_equal(
            np.bincount(y, minlength=5)[1:], [72] * 4
        )
        local_predictions[f"A{s:02d}__truth"] = y
        local_predictions[f"A{s:02d}__artifact"] = held["artifacts"]
        local_predictions[f"A{s:02d}__run"] = held["run"]
        for window in WINDOWS:
            for model in MODELS:
                p = classify(held[window], centroids[f"A{s:02d}__{window}__{model}"])
                local_predictions[f"A{s:02d}__{window}__{model}"] = p
                for cohort, mask in [
                    ("all", np.ones(len(y), dtype=bool)),
                    ("source_artifact_free", held["artifacts"] == 0),
                ]:
                    score = metrics(y[mask], p[mask])
                    score.update(subject=s, window=window, model=model, cohort=cohort)
                    scores.append(score)
    np.savez_compressed(a.out / "trial_predictions_LOCAL_ONLY.npz", **local_predictions)
    aggregates = []
    for cohort in ["all", "source_artifact_free"]:
        for window in WINDOWS:
            for model in MODELS:
                rs = [
                    r
                    for r in scores
                    if r["cohort"] == cohort
                    and r["window"] == window
                    and r["model"] == model
                ]
                assert len(rs) == 9
                aggregates.append(
                    dict(
                        cohort=cohort,
                        window=window,
                        model=model,
                        people=9,
                        n_test_trials=sum(r["n"] for r in rs),
                        mean_accuracy=float(np.mean([r["accuracy"] for r in rs])),
                        mean_balanced_accuracy=float(
                            np.mean([r["balanced_accuracy"] for r in rs])
                        ),
                        mean_kappa=float(np.mean([r["kappa"] for r in rs])),
                    )
                )

    def vals(window, model, cohort="all", field="accuracy"):
        return np.array(
            [
                next(
                    r[field]
                    for r in scores
                    if r["subject"] == s
                    and r["window"] == window
                    and r["model"] == model
                    and r["cohort"] == cohort
                )
                for s in SUBJECTS
            ]
        )

    deltas = 100 * (
        vals("imagery", "transfer_plus_48") - vals("imagery", "transfer_only")
    )
    summary = dict(
        status="Offline healthy-volunteer engineering benchmark; no claim of clinical or grand-challenge completion.",
        primary_comparison="transfer_plus_48 minus transfer_only, later-session imagery accuracy percentage points",
        primary=bootstrap_subjects(deltas),
        participant_gains_percentage_points=deltas.tolist(),
        participants_improved=int((deltas > 0).sum()),
        participants_tied=int((deltas == 0).sum()),
        chance_accuracy=0.25,
        aggregates=aggregates,
        matched_imagery_minus_precue={
            m: bootstrap_subjects(100 * (vals("imagery", m) - vals("pre_cue", m)))
            for m in MODELS
        },
        artifact_free_primary_balanced_accuracy_gain=bootstrap_subjects(
            100
            * (
                vals(
                    "imagery",
                    "transfer_plus_48",
                    "source_artifact_free",
                    "balanced_accuracy",
                )
                - vals(
                    "imagery",
                    "transfer_only",
                    "source_artifact_free",
                    "balanced_accuracy",
                )
            )
        ),
    )
    audit = json.loads(a.audit.read_text())
    summary["data_counts"] = {
        k: audit[k] for k in ["total_raw_trials", "total_retained_trials"]
    }
    summary["data_counts"]["T_trials"] = 2592
    summary["data_counts"]["E_trials"] = 2592
    summary["data_counts"]["artifact_flags_T"] = sum(
        f["artifact_flags_retained"]
        for f in audit["files"]
        if f["filename"].endswith("T.mat")
    )
    summary["data_counts"]["artifact_flags_E"] = sum(
        f["artifact_flags_retained"]
        for f in audit["files"]
        if f["filename"].endswith("E.mat")
    )
    summary["calibration_seconds"] = {
        f["filename"][:3]: f["calibration_run_seconds"]
        for f in audit["files"]
        if f["filename"].endswith("T.mat")
    }
    summary["dropped_trials"] = sum(len(f["dropped"]) for f in audit["files"])
    (a.out / "summary.json").write_text(
        json.dumps(summary, indent=2, allow_nan=False) + "\n"
    )
    (a.out / "scores_with_confusions.json").write_text(
        json.dumps(scores, indent=2) + "\n"
    )
    with (a.out / "scores_by_participant.csv").open("w", newline="") as f:
        keys = [
            "subject",
            "window",
            "model",
            "cohort",
            "n",
            "accuracy",
            "balanced_accuracy",
            "kappa",
        ]
        wr = csv.DictWriter(f, lineterminator="\n", fieldnames=keys)
        wr.writeheader()
        wr.writerows([{k: r[k] for k in keys} for r in scores])
    with (a.out / "aggregate_scores.csv").open("w", newline="") as f:
        wr = csv.DictWriter(f, lineterminator="\n", fieldnames=list(aggregates[0]))
        wr.writeheader()
        wr.writerows(aggregates)
    print(json.dumps(summary, indent=2), flush=True)
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )
    fig, axs = plt.subplots(1, 2, figsize=(11.5, 4.4), layout="constrained")
    colors = {
        "transfer_only": "#64768c",
        "transfer_plus_48": "#12897f",
        "target_only_48": "#b99755",
        "full_target_T_reference": "#262d3a",
    }
    labels = {
        "transfer_only": "Transfer only (0 target labels)",
        "transfer_plus_48": "Transfer + first run (48 labels)",
        "target_only_48": "First run only (48 labels)",
        "full_target_T_reference": "Full target T (288 labels)",
    }
    for m in MODELS:
        axs[0].plot(
            SUBJECTS,
            100 * vals("imagery", m),
            marker="o",
            color=colors[m],
            label=labels[m],
            linewidth=1.4,
        )
    axs[0].axhline(25, color="#aaaaaa", linestyle="--", linewidth=1)
    axs[0].set(
        xticks=SUBJECTS,
        xlabel="Held-out participant",
        ylabel="Later-session four-class accuracy (%)",
        ylim=(0, 100),
        title="All evaluation-session trials",
    )
    axs[0].legend(fontsize=8, frameon=False)
    pos = np.arange(4)
    width = 0.35
    for j, w in enumerate(WINDOWS):
        y = [100 * vals(w, m).mean() for m in MODELS]
        axs[1].bar(
            pos + (j - 0.5) * width,
            y,
            width,
            color=["#12897f", "#b7bdc5"][j],
            label=["Imagery (3.5–5.5 s)", "Pre-cue control (0–2 s)"][j],
        )
    axs[1].axhline(25, color="#777777", linestyle="--", linewidth=1)
    axs[1].set_xticks(
        pos, ["Transfer", "Transfer\n+ 48", "Target\n48 only", "Target\n288"]
    )
    axs[1].set(
        ylabel="Unweighted mean participant accuracy (%)",
        ylim=(0, 100),
        title="Same windows, channels and decoder",
    )
    axs[1].legend(fontsize=8, frameon=False)
    fig.suptitle(
        "One calibration run, evaluated on a different recording day", fontsize=13
    )
    fig.savefig(a.out / "calibration_comparison.png", dpi=180)
    fig.savefig(a.out / "calibration_comparison.svg")
    plt.close(fig)


if __name__ == "__main__":
    main()
